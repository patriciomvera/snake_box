import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s34958 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 999889283538255894) (lf 90117)) (node (lf 122608365592731) (lf 8456732677) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148527) (lf 98964368916532) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 1022424878559035428) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1384593) (lf 3318163) (lf 846777895753285664) (lf 1384593)) (node (lf 7046766629) (lf 1035930175722176540) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 112156897656908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 113254932381703) (lf 1044957171957956702) (lf 5435957263)) (node (lf 26941189316623) (lf 86868129923102) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8322416730) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111830139851395718072385586) (lf 8191183108030599725068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 7516635143) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447573) (lf 94566456721452) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070630109332) (lf 1044959918052671508) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 115457101795695841518534718) (lf 8560289127390813863950) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335429) (lf 3359035) (lf 972881979022753814) (lf 1335429)) (node (lf 10805829785) (lf 918828887084204060) (lf 10805829785) (lf 10805829785)) (node (lf 4228259873) (lf 117653784674358) (lf 4228259873) (lf 4228259873)) (node (lf 122060287901856) (lf 1022418282294476848) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 11476787339) (lf 3391851) (lf 7674728328156437577760) (lf 11476787339)) (node (lf 3154485291) (lf 113256409186332) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 963883578277150798) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 846758103201513484) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 8926494748) (lf 14027202705) (lf 14027202705)) (node (lf 131403519221903) (lf 954849988461625374) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 124803965173772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056518695862450) (lf 8191020979543525720078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776331) (lf 112159112527948) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638307581975) (lf 918829989817319470) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 124809065988118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3260741) (lf 7674566195271317061658) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 1035923578652311580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8322416694) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022421581366280248) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3187075) (lf 8560118003799113007142) (lf 112711552835723)) (node (lf 1417261) (lf 117656066375708) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 963886876812034132) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6125012663782550487052) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980732527781374738436) (lf 1035922479140667399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 86869875228702) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858316945) (lf 1022439170599796748) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 846761401870663694) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329101) (lf 117656066375685) (lf 1946329101) (lf 1946329101)) (node (lf 11585104751532957909018) (lf 95665833934894) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564384921) (lf 1022421579353014298) (lf 14564384921) (lf 14564384921)) (node (lf 3326229) (lf 882808890990297108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3293521) (lf 8191291202118238208026) (lf 204817)) (node (lf 88859811120685952419553286) (lf 102258474139676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 102263037919290) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 1022425979815510078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96217938927759) (lf 126452897726469) (lf 8191210149419573297200) (lf 96217938927759)) (node (lf 130304812916909) (lf 8456732700) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 117656200626262) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695761) (lf 7969714092754625363980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517438318590189256710) (lf 98964972421172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 927836089560449068) (lf 3691421747) (lf 3691421747)) (node (lf 963886882651390098) (lf 1022425976594284558) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443449529) (lf 7010555459613533536270) (lf 16443449529) (lf 16443449529))) (node (node (lf 34636696870927) (lf 7517011975) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916332548268) (lf 927840487606960180) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389304397) (lf 138001327063072) (lf 8389304397) (lf 8389304397)) (node (lf 3326241) (lf 103364427989014) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 855780690384781334) (lf 90119)) (node (lf 999903581619609754) (lf 783713199668314140) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 34638307647519) (lf 102262903357494) (lf 34638307647519) (lf 34638307647519)) (node (lf 122609976598687) (lf 1022439172210409508) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1646761) (lf 3391845) (lf 855787294031331360) (lf 1646761)) (node (lf 11342766245) (lf 927853678659469340) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 112158508351564) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 5682236762817187397644) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 117653515763719) (lf 8560289153779092930622) (lf 3288604689)) (node (lf 91276186993368266130636814) (lf 837756400565698590) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 126452293746788) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 972880883000999948) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320454292) (lf 9060712502) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 103915996881045) (lf 837765192095285294) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 137999446966294) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 103364025303060) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3506491) (lf 999907975236206614) (lf 1204363)) (node (lf 2617548835) (lf 94564711235612) (lf 2617548835) (lf 2617548835)) (node (lf 175926021586976) (lf 117656200593462) (lf 175926021586976) (lf 175926021586976)) (node (lf 811075) (lf 138001327194160) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7969930276531855818784) (lf 7453250302387237781643)) (node (lf 3959808043) (lf 113258154016796) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 113257214591054) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7969660049559096819724) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 9060728860) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 963857189192777758) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 1130491476795719692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566517) (lf 792711602964185102) (lf 8389566517) (lf 8389566517))) (node (node (lf 102265185853578) (lf 113258758275150) (lf 102265185853578) (lf 102265185853578)) (node (lf 1515577) (lf 954858786836348974) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 1022405086678351898) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3326221) (lf 7969714097152671875092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7010510430214329516058) (lf 1105927)) (node (lf 6641602578041397330052) (lf 98959670804508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 927843783860142138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022435875017654328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7010591507102250238000) (lf 7527046280383705464964)) (node (lf 90673421184014633310388236) (lf 7516930076) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 116556554780756) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 7010456379322219577356) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283283) (lf 94566926483500) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703085) (lf 783720899202629676) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 137998238924814) (lf 14027432081) (lf 14027432081)) (node (lf 16577781975) (lf 8191048001141289992206) (lf 16577781975) (lf 16577781975))) (node (node (lf 18144022454287) (lf 126450683035653) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 1035923580263383086) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777865) (lf 1022431474957811738) (lf 1777865) (lf 1777865)) (node (lf 3277079) (lf 1044938477575929876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3178841) (lf 6789140497428692369440) (lf 598041)) (node (lf 783718705347707014) (lf 117653515976732) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 102263038115898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 1022425980218163268) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113810124955787) (lf 8926511111) (lf 936852088934760504) (lf 113810124955787)) (node (lf 130303739076749) (lf 774706005648179230) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1035945570361720918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 846766899294666764) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 98964972994612) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 963864886579478572) (lf 12148170915) (lf 12148170915)) (node (lf 5973385285) (lf 1044959917650018318) (lf 5973385285) (lf 5973385285)) (node (lf 15638143161) (lf 7010591488410552565774) (lf 15638143161) (lf 15638143161))) (node (node (lf 52228882882575) (lf 8926511204) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685050028) (lf 963869283820683316) (lf 12685050028) (lf 12685050028)) (node (lf 1567320845683621916) (lf 1022425977802244128) (lf 1567320845683621916) (lf 1567320845683621916)) (node (lf 3260709) (lf 999883785980035094) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 972878680487821334) (lf 286731)) (node (lf 1318945) (lf 86867458637852) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 112158508154934) (lf 105015911243935) (lf 105015911243935)) (node (lf 14967054497) (lf 124807187578918) (lf 14967054497) (lf 14967054497))) (node (node (lf 1812045835) (lf 3408231) (lf 999902482107449376) (lf 1812045835)) (node (lf 11879653541) (lf 112156897542172) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 7896161339924160348238) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 846754804666581004) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 6711115781) (lf 7969930297422576746566) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 918821193724297246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 126452159610982) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 8191210129628363997196) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 102263507877946) (lf 32437539397651) (lf 32437539397651)) (node (lf 9002857885867424759956) (lf 95664222945326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 124806918242326) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 5903651739295679725588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3408193) (lf 6051252716781923729434) (lf 1597587)) (node (lf 11476983971) (lf 95661135872028) (lf 11476983971) (lf 11476983971)) (node (lf 97322144410151951708749891) (lf 8322236470) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 1022424879364341808) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3539313) (lf 7231952429390097743908) (lf 42334217805837)) (node (lf 11611234467) (lf 1035944469373550620) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1035941172449427534) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 720652908340887564) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 86869740339205) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 86868935524382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434569) (lf 1022413881831981068) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 891790796242731022) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236557) (lf 116557158940756) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639465) (lf 963865986091106350) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 1022408385213284378) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260687) (lf 6789140490831622602772) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3375433) (lf 7010591495007622332442) (lf 581639)) (node (lf 810742502202318980) (lf 954862082686615580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 963872580879171642) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 124807858847814) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 25840603766799) (lf 3359103) (lf 882808892869345328) (lf 25840603766799)) (node (lf 103915728511147) (lf 7517011996) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 1035944470984310868) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 6051252709085342334988) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230218758660702340) (lf 954858787440328750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 810742499248603180) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1130491476929937422) (lf 6107603027) (lf 6107603027)) (node (lf 16577798361) (lf 846764700405596174) (lf 16577798361) (lf 16577798361))) (node (node (lf 34636831121431) (lf 8926494810) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276699) (lf 963869282075590708) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1022439171539320858) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 8560172037099036901396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253511) (lf 3342681) (lf 846768000148488224) (lf 1253511)) (node (lf 1035923583015338118) (lf 7516635164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 954875277229064268) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960348811304) (lf 1044959921273897028) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600770206283894702214) (lf 95666437472284) (lf 8191291218610912624696) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 783713203292323870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 117656200904790) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 846773496364531724) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 112159112134710) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 94565516918828) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1022413882368851988) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007707) (lf 972880883135217678) (lf 1007707) (lf 1007707))) (node (node (lf 88521357615247) (lf 126452897906790) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 1035926877187555380) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938719) (lf 1130522264463933472) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211559) (lf 828750296124751894) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3178809) (lf 114361826410518) (lf 548899)) (node (lf 2214846481) (lf 86869874556956) (lf 2214846481) (lf 2214846481)) (node (lf 105015844126878) (lf 116554273030198) (lf 105015844126878) (lf 105015844126878)) (node (lf 1777873) (lf 1022431475763118118) (lf 1777873) (lf 1777873))) (node (node (lf 10403029131) (lf 3260777) (lf 7674701306558673305632) (lf 10403029131)) (node (lf 15637815465) (lf 112158642372636) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 963883575995449422) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 666609712141336588) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 126452897726492) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 105015240155303) (lf 8486430102297896402974) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439694991) (lf 124805710831654) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056371) (lf 666610811652964366) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 112156226453511) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772796967) (lf 95665967775790) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 138001460477974) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7010456383720266088468) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3547567) (lf 846764701210902554) (lf 106501)) (node (lf 55528894308389) (lf 954858784151683100) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8322318390) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 999895880944042032) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017453136196747268) (lf 3506547) (lf 846773498109362214) (lf 81000834017453136196747268)) (node (lf 12550791339) (lf 117653784674332) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 963886874530332756) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 936825693675896844) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 810742499852582956) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 86869875130398) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1022424876948422668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 1044913185855029262) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378253) (lf 116556688949255) (lf 1946378253) (lf 1946378253)) (node (lf 101716906541208) (lf 95665028546606) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384981) (lf 1022418280818081818) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 8191147083631627206676) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139271) (lf 3178833) (lf 972880883940524058) (lf 139271)) (node (lf 56628540203047) (lf 1035926877187244060) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 102262098313274) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 124809469460574) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81604190059559036492267526) (lf 3473791) (lf 999902483181191216) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 126452159528988) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 117654455795798) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 846764700271378444) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 95666438111278) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318457409680) (lf 837764097012875308) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 1022418280012775438) (lf 14295916739) (lf 14295916739)) (node (lf 2007257) (lf 7969714093854136991758) (lf 2007257) (lf 2007257))) (node (node (lf 52231030448159) (lf 8456454151) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150619963546) (lf 837768495193604148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107602973) (lf 1022408385615937568) (lf 6107602973) (lf 6107602973)) (node (lf 3178785) (lf 720660604922314774) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3473755) (lf 7010555469509138186272) (lf 1253509)) (node (lf 3825541159) (lf 954865381221548060) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 8486466156383682871372) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 1044959921408114758) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3624108039) (lf 972886383780364358) (lf 1187857)) (node (lf 1433647) (lf 810734802801426462) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 8456536154) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 7969786150348663422988) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 6711328773) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 1035922480617537580) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1022425976996937748) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902529118) (lf 8191210130727875624974) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606352326799) (lf 8926494832) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341879) (lf 98964368818228) (lf 8523341879) (lf 8523341879)) (node (lf 69825364418639) (lf 1022408385884373028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 936836688792256534) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 891803990382395414) (lf 155653)) (node (lf 122608365592719) (lf 8926511228) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705591) (lf 98964503134260) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038159) (lf 1022425978070679588) (lf 14967038159) (lf 14967038159))) (node (node (lf 1646737) (lf 3342687) (lf 7010591498306157215776) (lf 1646737)) (node (lf 3825606697) (lf 102262098051100) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 112157702963276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 113258757996572) (lf 8191246185913173721150) (lf 2214731789)) (node (lf 61026184060967) (lf 86869740535838) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 8456634458) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023669) (lf 855787292689154060) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 8321941509) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 810743597149618222) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 124804904730646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 693635708220522516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138823) (lf 3391803) (lf 999903577189629974) (lf 1138823)) (node (lf 10805829777) (lf 954857684640038940) (lf 10805829777) (lf 10805829777)) (node (lf 3825606689) (lf 1035945568885194806) (lf 3825606689) (lf 3825606689)) (node (lf 1859683) (lf 103365904982064) (lf 1859683) (lf 1859683))) (node (node (lf 13624270987) (lf 3457387) (lf 7969876233336327274528) (lf 13624270987)) (node (lf 3020251171) (lf 1035941170838618140) (lf 3020251171) (lf 3020251171)) (node (lf 14564270279) (lf 963883578411368526) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 7010429357724455305228) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 8321728519) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96218744414351) (lf 954849990743326750) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 1022401787203895308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 693632409685639182) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 963883579015348302) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407855654) (lf 927837186790375470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176198) (lf 124809468690454) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244301) (lf 846764700808249364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3293509) (lf 7969714100451206758426) (lf 1220741)) (node (lf 88255274414894044227608580) (lf 95665028186140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 46734412161093) (lf 8456634422) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1022424879901212728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3219847) (lf 855787294433984550) (lf 112711552868493)) (node (lf 26941055082509) (lf 117656200593436) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 963886876946251860) (lf 13893198019) (lf 13893198019)) (node (lf 15906472108) (lf 6493947545257412608012) (lf 15906472108) (lf 15906472108))) (node (node (lf 83418980840614172431630340) (lf 94566926385196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719377) (lf 86869875327006) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1044959917515800588) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 7010456380421731205134) (lf 7986667575) (lf 7986667575))) (node (node (lf 10477894764999764770828) (lf 117656804884566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11585104751532957843482) (lf 95665968152622) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 1130507970409906202) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 936852086518841364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3342673) (lf 8191327230915257237530) (lf 335889)) (node (lf 127004935774371) (lf 112155286749212) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630687899719) (lf 1035930177198932026) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1022435875420307518) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113810124972175) (lf 9060614149) (lf 7674728336952530599984) (lf 113810124972175)) (node (lf 130304007577741) (lf 6862963501421172195358) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1035945568885309526) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 8191075021639542636556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546404981246148614) (lf 98964972716084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 954857687458938924) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1022431474152505358) (lf 1744981) (lf 1744981)) (node (lf 1908953) (lf 7674638246268285353998) (lf 1908953) (lf 1908953))) (node (node (lf 52228882915343) (lf 8322318341) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685099188) (lf 927840487741177908) (lf 12685099188) (lf 12685099188)) (node (lf 5704884253) (lf 1022421579755667488) (lf 5704884253) (lf 5704884253)) (node (lf 3178789) (lf 855768595756695574) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 999895880608120854) (lf 286727)) (node (lf 8191210140627843104910) (lf 86865042718748) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672815) (lf 102263037575222) (lf 69823216672815) (lf 69823216672815)) (node (lf 122609909481630) (lf 1044959919126413348) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 7379454317793767374980) (lf 3424613) (lf 891816091050360864) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 954875276826345500) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1035940072803582028) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 5903597691702104670220) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 117656804573212) (lf 8191291225207982391364) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 7822338308443889827870) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 8322416740) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007219) (lf 999902480765272076) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 9060728886) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 954858784151748654) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721031) (lf 124805575901206) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 855765297221779476) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3522875) (lf 999913472794427414) (lf 1335435)) (node (lf 11208532131) (lf 94565516541980) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969377509408) (lf 6711623734) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 811043) (lf 855780692867924016) (lf 811043) (lf 811043))) (node (node (lf 1155085) (lf 3441009) (lf 8560289137286418513952) (lf 1155085)) (node (lf 3959775267) (lf 963886874261880860) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 113258019897422) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 8191020978444014092300) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 86867458637829) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 963857189998084126) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 1022407284762116108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564565) (lf 828740400520019982) (lf 7852564565) (lf 7852564565))) (node (node (lf 102264984453258) (lf 113258019799045) (lf 102264984453258) (lf 102264984453258)) (node (lf 3825655861) (lf 954858786970566702) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 1130491477735243802) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3227975) (lf 846773497304055834) (lf 122887)) (node (lf 774711505958748292) (lf 837768490630152220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 927843786141843514) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1022439173552586808) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828891447050372) (lf 3441021) (lf 7969822198936891752496) (lf 918828891447050372)) (node (lf 11068532859376786292748) (lf 8322236444) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448843) (lf 116556688998484) (lf 5436448843) (lf 5436448843)) (node (lf 7584210991) (lf 7674539165976971395084) (lf 7584210991) (lf 7584210991))) (node (node (lf 117110136316053) (lf 94566456066055) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703081) (lf 783720901484331052) (lf 7583703081) (lf 7583703081)) (node (lf 941365585509941392) (lf 1022401787338113038) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023657) (lf 8559982882616152113166) (lf 2023657) (lf 2023657))) (node (node (lf 34636831121435) (lf 8926396506) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 95665834033198) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777817) (lf 1130517866014703642) (lf 1777817) (lf 1777817)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3211609) (lf 846766900636844064) (lf 598057)) (node (lf 8486285992611741450374) (lf 6040240156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 927853679464792140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1022431477776384068) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198697611) (lf 86863432089605) (lf 999902483718062136) (lf 113811198697611)) (node (lf 130304812884109) (lf 774706005782396958) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 1035945570495938646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488242360368) (lf 7231862344203410636812) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797335) (lf 98965107212340) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 963864886713696300) (lf 12148170899) (lf 12148170899)) (node (lf 5973385237) (lf 124804502044692) (lf 5973385237) (lf 5973385237)) (node (lf 1108019664322756792) (lf 8191183109130111352846) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 52231030431767) (lf 9060728932) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 963869284625989684) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1022431475360464928) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1044919782924828694) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 999900278654697494) (lf 548875)) (node (lf 18144022470673) (lf 86868129726492) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015844126878) (lf 963883575726948406) (lf 105015844126878) (lf 105015844126878)) (node (lf 1827025) (lf 1022421580158320678) (lf 1827025) (lf 1827025))) (node (node (lf 1812062219) (lf 3424615) (lf 1044938478381236256) (lf 1812062219)) (node (lf 12416524453) (lf 1035940071326973980) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 954876376740692046) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 7010402336126691033100) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 6711115783) (lf 8560226107782356140102) (lf 11879456911)) (node (lf 97318524510375) (lf 918821193858514974) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945487) (lf 126452293828710) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023603) (lf 8191237151226128269324) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397643) (lf 102263642095674) (lf 32437539397643) (lf 32437539397643)) (node (lf 9002839869819446395028) (lf 1035923578652377134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 15235252246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 6493947549655459119124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3440961) (lf 6125039693076896153626) (lf 1597603)) (node (lf 8338730055520019054755) (lf 837765192095219740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8456454198) (lf 13356277955) (lf 13356277955)) (node (lf 64328477483045) (lf 1022425978875985968) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 855787294299766820) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 116555749425180) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 113258020077646) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 747674506507763724) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 86869740339207) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 86869740830750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 1022418279878557708) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007221) (lf 936826793187524622) (lf 2007221) (lf 2007221))) (node (node (lf 2214830107) (lf 116556554731525) (lf 2214830107) (lf 2214830107)) (node (lf 11511025036863824265240) (lf 963865986225324078) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549287205854838808) (lf 1130494776270176282) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3293455) (lf 846773496901402644) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1171591) (lf 3408207) (lf 8191183115727181119514) (lf 1171591)) (node (lf 1368103) (lf 963869282075574300) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 963872583160873018) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 124808529936464) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43432789811215) (lf 3383707) (lf 891816092124102704) (lf 43432789811215)) (node (lf 103915460059301) (lf 8322318364) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448781) (lf 116556554960980) (lf 5436448781) (lf 5436448781)) (node (lf 8523735119) (lf 6125039685380314759180) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 95666438012974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97318524526737) (lf 94564040228908) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 1022407284896333838) (lf 6107619411) (lf 6107619411)) (node (lf 16577798329) (lf 7010483402019495477262) (lf 16577798329) (lf 16577798329))) (node (node (lf 52229017165847) (lf 9060712538) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911211163) (lf 98962086740020) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1130525562596212762) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408159) (lf 8191291198819703324692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3359067) (lf 7010510433512864399392) (lf 1384583)) (node (lf 1384489) (lf 8321941532) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 954875279510765644) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 1022431477910601798) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842263877932630150) (lf 98959536390151) (lf 8191327247407931654200) (lf 7600842263877932630150)) (node (lf 8707709976289488486540) (lf 783713204902936606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784587) (lf 126450683117658) (lf 52232238784587) (lf 52232238784587)) (node (lf 958547) (lf 7010555458514021908492) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 116557158711350) (lf 3825410069) (lf 3825410069)) (node (lf 31339638464533) (lf 94566322225196) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 124807187431444) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007675) (lf 999902480899489806) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282395) (lf 126452763705446) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 98963563429940) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 1022439171941974048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 103364830691350) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 118759872987158) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 810742494416699420) (lf 2214830105) (lf 2214830105)) (node (lf 12819218590) (lf 116555749425206) (lf 12819218590) (lf 12819218590)) (node (lf 14564335777) (lf 1022435873809694758) (lf 14564335777) (lf 14564335777))) (node (node (lf 11476770955) (lf 3309929) (lf 7969849211738563002400) (lf 11476770955)) (node (lf 15637881001) (lf 954876376337989660) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 963883576666538062) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 5682263784414951669772) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 7516422149) (lf 8560262142076933308496) (lf 14026940557)) (node (lf 97318524477583) (lf 927828392979054622) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 124807724097604) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859795) (lf 5682263785514463297550) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 112159246467148) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930791) (lf 837765196524503086) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 124807723646998) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3359043) (lf 7010483408616565243930) (lf 172037)) (node (lf 55528894341157) (lf 963865983540641820) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8456536118) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1022439173015715888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098436) (lf 3539315) (lf 8191147093527231856678) (lf 81000834017453136398098436)) (node (lf 11745452171) (lf 117654455762972) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 963886875201421396) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 972854491231731724) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004497941) (lf 94566925910060) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719405) (lf 1035914784036143134) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226540220432) (lf 1022425976460066828) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800663) (lf 5903651735997144842254) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 117656804606038) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 95665833852974) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1130504671874973722) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 846777894947979284) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204807) (lf 3211601) (lf 999902481704796186) (lf 204807)) (node (lf 88858040197222780681601030) (lf 98963563118620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954875284611965060) (lf 102262903619642) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076843046387410583718) (lf 127558584074344) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370651179753903570950) (lf 3506559) (lf 1044938479454978096) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 126452293746716) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1035945568885227606) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7010483400919983849484) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 95665833492487) (lf 30238650327059) (lf 30238650327059)) (node (lf 97318457376912) (lf 918828889500385324) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916691) (lf 124807187382286) (lf 14295916691) (lf 14295916691)) (node (lf 2007225) (lf 8191075022739054264334) (lf 2007225) (lf 2007225))) (node (node (lf 17044242358287) (lf 9060728922) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 918833286070501428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353549) (lf 1022413883174158368) (lf 8389353549) (lf 8389353549)) (node (lf 3211553) (lf 747682203089190934) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384581) (lf 3490139) (lf 7674638256163890004000) (lf 1384581)) (node (lf 7046766631) (lf 963872580610506780) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 963882477960216652) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 1022435876628267088) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 9060139036) (lf 999907981544636486) (lf 1140973581)) (node (lf 26941189349415) (lf 837756396002263070) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 126451354222682) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 8191147079233580695564) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 8926298166) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740181) (lf 1035922480751755308) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1022431474555158548) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529086) (lf 8560145012202737745934) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122608365609119) (lf 9060712560) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 98964503035956) (lf 4228243487) (lf 4228243487)) (node (lf 52232641437727) (lf 1022418281489170468) (lf 52232641437727) (lf 52232641437727)) (node (lf 3375405) (lf 972865486348091414) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3408175) (lf 999890383049900054) (lf 286725)) (node (lf 855771900802187406) (lf 8456732679) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216705583) (lf 98964503232564) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967038111) (lf 1022431475628900388) (lf 14967038111) (lf 14967038111))) (node (node (lf 1384601) (lf 3514795) (lf 7969822190140798730272) (lf 1384601)) (node (lf 7046832169) (lf 102262903357468) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 112158508269644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1044959923018727518) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 116557292929052) (lf 8191291221909447508030) (lf 3288473613)) (node (lf 34637904994319) (lf 86869874753566) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929432590) (lf 8456732762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056437) (lf 891816089708183564) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 8926494774) (lf 14563942553) (lf 14563942553)) (node (lf 134702591025317) (lf 810743598760230958) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 137999044263958) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 720657306387398676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3440955) (lf 1044939574134423574) (lf 1204359)) (node (lf 88521290481808) (lf 963864884028997660) (lf 88521290481808) (lf 88521290481808)) (node (lf 175926021652528) (lf 117655261069366) (lf 175926021652528) (lf 175926021652528)) (node (lf 827491) (lf 124807187660848) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3285391) (lf 7674737335355692335136) (lf 11476885643)) (node (lf 3959791659) (lf 113257214492700) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 113256409284686) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 7231790286609372577804) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 9060712476) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 963857187716382750) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 1130488178260787212) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566565) (lf 720654007852515342) (lf 8389566565) (lf 8389566565))) (node (node (lf 86871821664394) (lf 113258758094926) (lf 86871821664394) (lf 86871821664394)) (node (lf 93696104730989123407855638) (lf 927837189072076846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621101266) (lf 138003608223766) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260685) (lf 7010483405318030360596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3342661) (lf 8191075029336124031002) (lf 1351813)) (node (lf 99517413499043) (lf 95665833492508) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 8456732726) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1022425979412856888) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774698310208405636) (lf 3375485) (lf 999902482510102566) (lf 774698310208405636)) (node (lf 11068262641749675245580) (lf 6711623708) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893197963) (lf 116554944168020) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 6789095450437302304780) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371656237060) (lf 94565516541959) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703087) (lf 783720896786710572) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 1022398488803180558) (lf 14027448465) (lf 14027448465)) (node (lf 2023655) (lf 7305604285601620901902) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 6711623685) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 1035923579323858990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777877) (lf 1022424877887946778) (lf 1777877) (lf 1777877)) (node (lf 3211543) (lf 972880883537870868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3424599) (lf 8560289133987883630618) (lf 598033)) (node (lf 127005338443943) (lf 113254932594716) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834057990211) (lf 102262903799866) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 1130525565012131902) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 113811198713999) (lf 8926396423) (lf 8191291214212866113584) (lf 113811198713999)) (node (lf 103915460010125) (lf 7895981169550786134046) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 117656066490454) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992464) (lf 8560009903114404757516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546408279848181766) (lf 98964972798004) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 963864884297777196) (lf 3959873587) (lf 3959873587)) (node (lf 5704933397) (lf 1022435872199081998) (lf 5704933397) (lf 5704933397)) (node (lf 1908921) (lf 8191147080333092323342) (lf 1908921) (lf 1908921))) (node (node (lf 52231030431771) (lf 8926494820) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685099180) (lf 954862085371232308) (lf 12685099180) (lf 12685099180)) (node (lf 8389304349) (lf 1130507970812559392) (lf 8389304349) (lf 8389304349)) (node (lf 3195173) (lf 891797393312530454) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 103366441500694) (lf 548871)) (node (lf 999903581619609742) (lf 927828389891653660) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 69823216672799) (lf 963882476215304246) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967054545) (lf 1022413883576811558) (lf 14967054545) (lf 14967054545))) (node (node (lf 1138699) (lf 3457381) (lf 936852087324147744) (lf 1138699)) (node (lf 12416524455) (lf 963882476215304220) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 112158508449868) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 6124958620587021942796) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 8926216220) (lf 8191327254005001420868) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 7896125284738862252062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 8456634468) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056439) (lf 1044938477039058956) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 102263507779642) (lf 32437673631771) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 963865983540707374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775720983) (lf 124805710135318) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 972858889278242836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3350935) (lf 999917870841004054) (lf 1597579)) (node (lf 11476967587) (lf 94566321848348) (lf 11476967587) (lf 11476967587)) (node (lf 175925618933792) (lf 126450683035702) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892579) (lf 1022421580829409328) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3457393) (lf 846773497975144484) (lf 24740957921293)) (node (lf 3959775243) (lf 116554273030172) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 113258154115150) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 86870479028254) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 963857190132301854) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1022408384273760268) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 103363622649870) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 113258758373454) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825655849) (lf 963865983809404974) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 8560009907512451268628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3260743) (lf 7010555466210603302938) (lf 188423)) (node (lf 810740302977712260) (lf 918833285130780700) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115943860034904068) (lf 954865383906115642) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288199) (lf 1044959920468590648) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3473789) (lf 8560118009296671146032) (lf 918828891648401540)) (node (lf 11068532859376786243596) (lf 8456454172) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921869) (lf 116556554862676) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 7969687071156861091852) (lf 8523735143) (lf 8523735143))) (node (node (lf 810731505810817156) (lf 95666437537838) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7583703057) (lf 783720901618548780) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1130488178395004942) (lf 1728595) (lf 1728595)) (node (lf 2023641) (lf 6493974567954688507918) (lf 2023641) (lf 2023641))) (node (node (lf 52229017165851) (lf 9060614234) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399648923) (lf 95665968250926) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087579) (lf 1022435873004388378) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 7969849205141493235732) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 7010501426313609642016) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 6711328796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 927853681746493516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1022435875822960708) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113811198828687) (lf 86870478536732) (lf 7969849224932702535736) (lf 113811198828687)) (node (lf 6936768500368374268044) (lf 783713200205316126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 117656066588758) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312604388730732592) (lf 7010510422517748121612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410071) (lf 98964973010996) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 94564711612460) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 855787292823371790) (lf 1024123) (lf 1024123))) (node (node (lf 52231030431759) (lf 126451354222599) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341815) (lf 963869284760207412) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 1130517866417356832) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326245) (lf 747685501624123414) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 104466221613078) (lf 286739)) (node (lf 2214846493) (lf 86868935032860) (lf 2214846493) (lf 2214846493)) (node (lf 12819316910) (lf 113255738097718) (lf 12819316910) (lf 12819316910)) (node (lf 14966988961) (lf 1022424878693253158) (lf 14966988961) (lf 14966988961))) (node (node (lf 5033287691) (lf 3457383) (lf 7231979448788838760480) (lf 5033287691)) (node (lf 15637749925) (lf 112157702848540) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 954876379022393422) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7674485122781442850828) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 9060515868) (lf 8191327255104513048646) (lf 14026940559)) (node (lf 105015240155307) (lf 7896134291938117009438) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 126452293927014) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 8191291194421656813580) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 954875280114745420) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 95665028251694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 16845864982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 6789095454835348815892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 6493974574551758274586) (lf 7158066364012550996100)) (node (lf 1351717) (lf 918829986595848220) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 126450683117622) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 999902482375884836) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 116556554731548) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 113258154295374) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 103363488432140) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 86870479306782) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 86869875048478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226540220488) (lf 124807187365900) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16443416757) (lf 972855590743359502) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 116557159039060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 95664223240238) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205720621080) (lf 1022413882771505178) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3326223) (lf 7231916391796985692180) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3440975) (lf 855787293628678170) (lf 1368199)) (node (lf 30239724216359) (lf 98962086723612) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 102261293006906) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 138002669469776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 43433863553039) (lf 3408255) (lf 936852088397889584) (lf 43433863553039)) (node (lf 95119232770189) (lf 8456536092) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 116556689178708) (lf 5167947789) (lf 5167947789)) (node (lf 8523735087) (lf 6493974566855176880140) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087250813060) (lf 95665028186119) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 797232803100295312) (lf 94566321930284) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151171) (lf 1022408384407977998) (lf 5839151171) (lf 5839151171)) (node (lf 16577667257) (lf 7305631307199385174030) (lf 16577667257) (lf 16577667257))) (node (node (lf 34636831121423) (lf 8456454149) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 98964368441396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107603021) (lf 1044959918455324698) (lf 6107603021) (lf 6107603021)) (node (lf 3490079) (lf 8191327227616722354196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3391835) (lf 6789194540624220913696) (lf 1646727)) (node (lf 2751782949) (lf 8456159260) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 963882476483821644) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 1022435875957178438) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600842271574581174406) (lf 98965106622492) (lf 999903583498125374) (lf 7600842271574581174406)) (node (lf 8707709974640019669132) (lf 783713205037154334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 7517012058) (lf 44535523139599) (lf 44535523139599)) (node (lf 958515) (lf 7231916387398939181068) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 117656670355510) (lf 5972893717) (lf 5972893717)) (node (lf 11363716797751741530148) (lf 94566456442924) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134704738771141) (lf 1022421578950361108) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 7674701296663068655630) (lf 2056379) (lf 2056379))) (node (node (lf 122606352326811) (lf 126452897923174) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228309039) (lf 98964368736308) (lf 4228309039) (lf 4228309039)) (node (lf 52232909873183) (lf 1130525562998865952) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260711) (lf 855771894291628054) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 122058407919638) (lf 1138821)) (node (lf 2214830097) (lf 94561624227868) (lf 2214830097) (lf 2214830097)) (node (lf 4228325425) (lf 116556554731574) (lf 4228325425) (lf 4228325425)) (node (lf 1777825) (lf 1022439172344627238) (lf 1777825) (lf 1777825))) (node (node (lf 13624254603) (lf 3342697) (lf 8191210140623480274976) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 963883575726948380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 8486466157483194499150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958091) (lf 5903624713299868942348) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 9060614172) (lf 8560289163674697580624) (lf 11879587985)) (node (lf 105015240155279) (lf 927828393113272350) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 1022395190134030348) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859763) (lf 5903624714399380570126) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 112159112429644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638441930775) (lf 837765196658720814) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 124807857881110) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 8191048004439824875540) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3178821) (lf 7231844337501482516506) (lf 303109)) (node (lf 88253503491431971867082756) (lf 95663551791132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 126452159529014) (lf 14161633475) (lf 14161633475)) (node (lf 107598382910851810972958756) (lf 1044959919931719728) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 95117487743115) (lf 3252619) (lf 8560081975002093977638) (lf 95117487743115)) (node (lf 12550758563) (lf 1035945568885194780) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 8486466160781729382484) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 999876089398607884) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 94567060422700) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 1035914784170360862) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716465226405969936) (lf 1022431474018287628) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523800631) (lf 6493947546356924235790) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214830101) (lf 117656670568534) (lf 2214830101) (lf 2214830101)) (node (lf 32439015923739) (lf 95665968070702) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777879) (lf 124807187480602) (lf 1777879) (lf 1777879)) (node (lf 3277077) (lf 8191183112428646236180) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335877) (lf 3244369) (lf 7969849208440028119066) (lf 335877)) (node (lf 88859811084653856798556166) (lf 98964368424988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 102263037837370) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 138004280082536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 7674701315354766327856) (lf 81605370723237347941498886)) (node (lf 130304007577765) (lf 8322416668) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 117655261102166) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040714415) (lf 7305631306099873546252) (lf 16040714415) (lf 16040714415))) (node (node (lf 47832447049751) (lf 95666438127662) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318323159184) (lf 918828890305691692) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134467) (lf 1022421578547707918) (lf 14430134467) (lf 14430134467)) (node (lf 16443580633) (lf 8560009904213916385294) (lf 16443580633) (lf 16443580633))) (node (node (lf 34636696870935) (lf 126452897726564) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 918833288352202804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107537437) (lf 1022418281220735008) (lf 6107537437) (lf 6107537437)) (node (lf 3244321) (lf 792718200033984534) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646725) (lf 3539291) (lf 7969786161343779700768) (lf 1646725)) (node (lf 3288670245) (lf 102260621656092) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 963882478765523020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 1022439175163199568) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 102263641554972) (lf 999913479102775376) (lf 2214731791)) (node (lf 26941189349391) (lf 963857187447685150) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104534031) (lf 126452159529050) (lf 52232104534031) (lf 52232104534031)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 126452763508790) (lf 10805780629) (lf 10805780629)) (node (lf 103915996995733) (lf 94566322405420) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070630109380) (lf 1022435872601735188) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902398014) (lf 8191291195521168441358) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014032031887) (lf 8456634375) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 1035926878664048692) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 124807187562532) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391789) (lf 999887084514967574) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548869) (lf 3440943) (lf 103365904564246) (lf 548869)) (node (lf 999887088878043278) (lf 9060728956) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 69823216705567) (lf 102260621656118) (lf 69823216705567) (lf 69823216705567)) (node (lf 14966972575) (lf 1022435873675477028) (lf 14966972575) (lf 14966972575))) (node (node (lf 1646745) (lf 3375461) (lf 8191183119025716002848) (lf 1646745)) (node (lf 7046897705) (lf 102263037575196) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 112158642487372) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 5460875833932270125068) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 117653515763717) (lf 8191327250706466537534) (lf 5435957261)) (node (lf 61026184060943) (lf 837756400431480862) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 126452159529060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007267) (lf 936852085981970444) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 8321941511) (lf 14564139161) (lf 14564139161)) (node (lf 134702591025301) (lf 810743598894448686) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070629994644) (lf 124805307432982) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293443) (lf 828743699054903316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3473723) (lf 999906875724562454) (lf 1335431)) (node (lf 1335331) (lf 94564040146972) (lf 1335331) (lf 1335331)) (node (lf 175926021652512) (lf 117656066375734) (lf 175926021652512) (lf 175926021652512)) (node (lf 843875) (lf 103365905178672) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3375473) (lf 7969885240535582031904) (lf 13624369291)) (node (lf 3020251147) (lf 113258019799068) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 1035941170838716494) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 7674512144379207122956) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 8926511132) (lf 1543675923) (lf 1543675923)) (node (lf 105015105872015) (lf 963857188387471390) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 1022405085738827788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566549) (lf 747675606019391502) (lf 8389566549) (lf 8389566549))) (node (node (lf 102265185853586) (lf 113257214492679) (lf 102265185853586) (lf 102265185853586)) (node (lf 93696104730988573316399126) (lf 954858784554647598) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068102) (lf 127558583386134) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293453) (lf 7674566191972782178324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3162439) (lf 8560009910810986151962) (lf 1613957)) (node (lf 99517413531813) (lf 95665967710236) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 918836586887086138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1022431476971077688) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3391869) (lf 846777896827027504) (lf 918813498284261508)) (node (lf 11068532859376786292772) (lf 126450683035676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 927853687049044106) (lf 116555749474388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 846761401736445964) (lf 8523751535) (lf 8523751535))) (node (node (lf 117108257235091) (lf 94566321848325) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688721) (lf 7527055302971760164908) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432137) (lf 124804099391502) (lf 14027432137) (lf 14027432137)) (node (lf 2023639) (lf 7674539167076483022862) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454295) (lf 6711623687) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559987) (lf 1035923580129165358) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 1022425977399590938) (lf 14564368537) (lf 14564368537)) (node (lf 3227927) (lf 999902481302142996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3490135) (lf 6493992592248802672672) (lf 335897)) (node (lf 127005338427555) (lf 116553870131228) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 102263038017594) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 1044959920871243838) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 96217938911371) (lf 8926494727) (lf 855787295641944120) (lf 96217938911371)) (node (lf 130304812884133) (lf 774706003366477854) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 117656200708182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992432) (lf 6493992581253686394892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 98964972896308) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 963864885774172204) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 1022439170734014478) (lf 46734814781461) (lf 46734814781461)) (node (lf 1777849) (lf 846777894545326094) (lf 1777849) (lf 1777849))) (node (node (lf 34636696838159) (lf 8456536069) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 963869282344288308) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389238813) (lf 1022424878290599968) (lf 8389238813) (lf 8389238813)) (node (lf 3227941) (lf 936833390257324054) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 855785088431357974) (lf 155659)) (node (lf 999903581552459918) (lf 963857187447488540) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 112156226453558) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827033) (lf 1022418281623388198) (lf 1827033) (lf 1827033))) (node (node (lf 1006739467) (lf 3359079) (lf 972880884343177248) (lf 1006739467)) (node (lf 15637749927) (lf 112156226453532) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 112158642765900) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 6493893502061884063756) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 9060433948) (lf 8560262135479863541828) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 918821191442595870) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 8456732772) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 50029859676187) (lf 102262098051079) (lf 50029859676187) (lf 50029859676187)) (node (lf 9002857885867424759972) (lf 95663551856686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 124806381305878) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 999880487445118996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1044957166320730134) (lf 1335443)) (node (lf 12013838499) (lf 94566456066076) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 7516930102) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 855780694478536752) (lf 1859779) (lf 1859779))) (node (node (lf 42333143965709) (lf 3482023) (lf 7231916400593078714404) (lf 42333143965709)) (node (lf 11745468587) (lf 116554944118812) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 113258019979342) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 693631310174011404) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 86868935032839) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 86868130218014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 792710506875322380) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 855761998686896142) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236565) (lf 116557158842452) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825655833) (lf 963865985285799982) (lf 3825655833) (lf 3825655833)) (node (lf 12691760790363645214744) (lf 1130493676758532122) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 6493992585651732906004) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3342663) (lf 8191147086930162090010) (lf 319495)) (node (lf 810742502000967812) (lf 927840484519739420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289283) (lf 954865384040333370) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 124807724630084) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3539325) (lf 855787295105073200) (lf 1171471)) (node (lf 97318390292645) (lf 126450683117596) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448837) (lf 116556689080404) (lf 5436448837) (lf 5436448837)) (node (lf 7449927759) (lf 8191048000041778364428) (lf 7449927759) (lf 7449927759))) (node (node (lf 954846693886673028) (lf 927837189810274350) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 91882494582086001678942224) (lf 810742496966901804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 1022405085873045518) (lf 5839167571) (lf 5839167571)) (node (lf 2023609) (lf 6789122473134578204686) (lf 2023609) (lf 2023609))) (node (node (lf 18144022421519) (lf 8322236421) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399583387) (lf 95665968349230) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107586587) (lf 1130522264061280282) (lf 6107586587) (lf 6107586587)) (node (lf 3244315) (lf 8191210134026410508308) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3277145) (lf 7231862355198526914592) (lf 1187975)) (node (lf 1035923583082487942) (lf 126450682740764) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 7896161338824648720460) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 1022439174357893188) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 94567060045852) (lf 8191210153817619808312) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 783713202621235230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 117656200806486) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974965) (lf 6789194529629104635916) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 102263507337270) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 1035922479141044268) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 1022405086275698708) (lf 5704818709) (lf 5704818709)) (node (lf 1040507) (lf 936852086116188174) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572614550798358) (lf 126452159528965) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 98962758123572) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 792721498568917014) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 108864268189718) (lf 548883)) (node (lf 2214846489) (lf 86869740339228) (lf 2214846489) (lf 2214846489)) (node (lf 12819316894) (lf 113258019799094) (lf 12819316894) (lf 12819316894)) (node (lf 1826977) (lf 1022425978204897318) (lf 1826977) (lf 1826977))) (node (node (lf 9597722763) (lf 3211625) (lf 7305766425083811184672) (lf 9597722763)) (node (lf 12416589993) (lf 112158508154908) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 954876379156611150) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 8190993956846249820172) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 126450682527749) (lf 8560262136579375169606) (lf 10805715085)) (node (lf 97318524510351) (lf 927828390697353246) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 8456732784) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 8191327223218675843084) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 112156226453509) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 95665833558062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 124807320944662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227913) (lf 846761402273316884) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3522881) (lf 6789122479731647971354) (lf 1089541)) (node (lf 55528357404707) (lf 927837185984806940) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 7517012022) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 1022435874480783408) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 6789194543922755797030) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 116556688949276) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 113258154393678) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 855760899175268364) (lf 8389501029) (lf 8389501029))) (node (node (lf 945853788618653843) (lf 783720902088310828) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8781505959233624260750) (lf 86869740912670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396576851988690042896) (lf 1022421578413490188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 999877188910235662) (lf 2023543) (lf 2023543))) (node (node (lf 1946378261) (lf 116557159055444) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 1035923578652672046) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 1130500273828397082) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 7969786154746709934100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3457359) (lf 936852086921494554) (lf 1630343)) (node (lf 56628540153895) (lf 98962757812252) (lf 56628540153895) (lf 56628540153895)) (node (lf 954873085387358340) (lf 1035930175722438714) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394310) (lf 124809066807384) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 43433863667727) (lf 3441023) (lf 972880885416919088) (lf 43433863667727)) (node (lf 103915460059277) (lf 126451354222620) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 116556689277012) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 6789122472035066576908) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836387863) (lf 95665833492485) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318457409704) (lf 837764094731173932) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430150867) (lf 1022413881966198798) (lf 14430150867) (lf 14430150867)) (node (lf 2007273) (lf 7674566188674247294990) (lf 2007273) (lf 2007273))) (node (node (lf 52229017165839) (lf 8926511194) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 837768495059386420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353557) (lf 1022407286104293408) (lf 8389353557) (lf 8389353557)) (node (lf 3522847) (lf 8560262109091584475156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187973) (lf 3440987) (lf 846773497706709024) (lf 1187973)) (node (lf 3288670247) (lf 927843783054671900) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 963882477154910284) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541313192) (lf 1022439174492110918) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7600842271574514024582) (lf 8925921308) (lf 972885284268736580) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 810734802667208734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 8322318426) (lf 52232238784583) (lf 52232238784583)) (node (lf 974947) (lf 7674638245168773726220) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 8926216246) (lf 3825475609) (lf 3825475609)) (node (lf 11363716797751741530132) (lf 94566322307116) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311307415701) (lf 1022424877485293588) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756268) (lf 7969849201842958352398) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282383) (lf 8322416645) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309023) (lf 98964502954036) (lf 4228309023) (lf 4228309023)) (node (lf 69825364451359) (lf 1044959918857977888) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 891800691847462934) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 936853181466918934) (lf 1204357)) (node (lf 10625473221738958618640) (lf 837764092583575580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228325409) (lf 116556688949302) (lf 4228325409) (lf 4228325409)) (node (lf 1712289) (lf 1044959919260631078) (lf 1712289) (lf 1712289))) (node (node (lf 10403045515) (lf 3359083) (lf 8560145022098342395936) (lf 10403045515)) (node (lf 1400875) (lf 113255738097692) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 963883577471844430) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 6493920523659648335884) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 8321728517) (lf 8560289168072744091736) (lf 14027071633)) (node (lf 131404458762415) (lf 7896161313535881281566) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 1022398488668962828) (lf 131406606491791) (lf 131406606491791)) (node (lf 1728691) (lf 7010429358823966933006) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 112157702848519) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772698647) (lf 918829989012013102) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 124808529051670) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3195205) (lf 7305631313796454940698) (lf 565253)) (node (lf 88255274378863047984037892) (lf 95664222879772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 126452293746742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 124807187726392) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112709673787531) (lf 3449251) (lf 7010591501604692099110) (lf 112709673787531)) (node (lf 12550758539) (lf 117655261069340) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 963886876006727764) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 5903651734897633214476) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 94564711235591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 86869741010974) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 1022435872064864268) (lf 14027448525) (lf 14027448525)) (node (lf 7986798679) (lf 6789095451536813932558) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830093) (lf 117655261069319) (lf 2214830093) (lf 2214830093)) (node (lf 11585104751532957909034) (lf 95665028628526) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564384921) (lf 138001327013914) (lf 14564384921) (lf 14564384921)) (node (lf 3293461) (lf 855787293226024980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598021) (lf 3260753) (lf 8191210137324945391642) (lf 598021)) (node (lf 88859811120682653817520134) (lf 98964502642716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56629748359235) (lf 102262903701562) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908841) (lf 1022424880303865918) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590043142) (lf 113258757996549) (lf 7969849220534656024624) (lf 81605370723245044590043142)) (node (lf 103915728511117) (lf 8456634396) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 117656066408534) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 7674566187574735667212) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84022336846697872777953286) (lf 95666572345390) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 927836087278747692) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022424877082640398) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 846773496498749454) (lf 16443580601) (lf 16443580601))) (node (node (lf 52228882915351) (lf 8926396516) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 927840485325258804) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389353501) (lf 124807187529760) (lf 8389353501) (lf 8389353501)) (node (lf 3277089) (lf 828746997589819414) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3342685) (lf 8191147090228696973344) (lf 1253521)) (node (lf 3825541157) (lf 102261292744732) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 963882478899740748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 1044959922079203408) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 112159112134684) (lf 999917877149286488) (lf 3288473615)) (node (lf 34637904994343) (lf 86867458834462) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 126452293746778) (lf 52232104501263) (lf 52232104501263)) (node (lf 679987) (lf 846777894411108364) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 8926396470) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447589) (lf 94566456623148) (lf 103916265447589) (lf 103916265447589)) (node (lf 972894631594852500) (lf 1022439171136667668) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544365527102) (lf 8191327224318187470862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 122606218076303) (lf 9060728944) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 1035926878798266420) (lf 8523341855) (lf 8523341855)) (node (lf 69825364353055) (lf 1022421580024102948) (lf 69825364353055) (lf 69825364353055)) (node (lf 3457325) (lf 1044923081459761174) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe1ff91e48fff22bc3ff527d8b8a15fa93dcd6f1a4e06d46d452798086011493bc733227949d681a8f9f036a3b52893d127084d468e1549216a2670aa489942d185a21aaa410c7772346208242bc8af10ad49ce2f78778a4e3233c3c78424a3cb1db48f28776a4ab15b492a526f83e245aa40bc81724d549b6152921691270cec449526b86c20eac1d152699012209a401c8d31005499e13a8e1ea4cb0c5c18e83dca49f01b492780ba91270a841854855912622fc42a52638b721682446c8af111949862e285828f57012c46087ab01b5191636686448f2f22f43cb806c8fc3218c10f882d0fc148de03692370479497e39286b70c4a0e4c11a863b0eee497644588bf1195353618c826a9a9349746a681c71a9149760e781c91b0935466d58d5103b6362292dc8690f8723043e152598b96022a91ec183247922d646488b50e01495e27c858f1345490e10f92430f8d4956928814124a721ac3dcc8c30f71494624985b4a49f48fc3ca47b3901622043d95191824e05823d0d1910f4148ee240852a880348ec2008bcea49b0d8c1b28bd4a4970e9446b8815917e2052924c72d116f22fc45b870090db22f443652478096024c10f80d90fb2491646087aaa48722f43ee5227a486489c66f52438bde17e4655524187e60fe460444018802311242dc85b247f230c3d0523d823a022a91dc403080a2e5a91cc11f011548de3f28794a46b175c562523390da22f442e479980da1e64452923190de16d2917c053066d1f9e45e87e693d727a44f5808aa45b0454045522ba24e1092914c187011506a638b870d2451069e0d48029034d48a62de85a4a44f17cc6505225854a0f0a911c16d02f61652415c3c31056174a2c3c27d047915fe2bf87090b0d488621d84330af9487e1b7836d23b520ae415883910f9219645f8864a43b20e44154817902e22564578894a3531dcc20191a891a30cec186482191a220843bdc76f0ef61bec1df521ba286231290cc339065d485e3b983ed235146f635a91bca35f189c8d752158e721b343bc5213822603c2908c4670c89483e385836d0afa113c01a520d8cc21b9a905c1b3037a3e62904c33b0851481e25e84e4a40b12ac0455197a32e01b240fc881103d480e2db91f6a40306c416548a38d8e1de2346c8a30d1947fe3b6873b0ef9231e2b591068f171e2c46351fd8a5e1ba28fdc2b90d5547e60768526a3d347a443251f78aae16928fac70b0e3e1602439c8d310e51dfe3b7877ea3e71b4c3bf51f1885247be46388c9106147b639e877c8b5315642ad803486b3468c401435786b202041ab45a38b521c442d151eb8daa1dbc39e840b0ef547a645f88d6a3cf13142618034a3cb46dc8f1c76f0e721b343bd46498c4e19228f0c62d0db211ec3a4865ca3bf12f48bb489f8c5a18c413547918f22227c346487b8d1a2314469889e8f1b1e3443d51dd919221d28edc4c1097e00d28a0d14110e9476601881a4887b029c21e81350069475e18c835aa3ab0d2437351d38cc2191a8e8d1b511ad473e31786310069473639d85f90ef1472e2968526a393067c0d08034a38f231c46488a8a38b449445351c38d6a46c4373880311a6229a8bbc6c122ed470636391bf8ede1dea8dec3490dd146ee07682b908220cca8dcc2b9066546de8d188d0a3571dbc15091aa900f201c8dac8bf112546ce154830aa3630a8419e830a9143228434651af88ce19228d6c11906b546ae1fe833b0f02468418551a986ca0efa3bcc76f0ef1469e07b80f5013e044408990792012071c82651a585520d1418551a391a62312404c8af1011468640488af11b1467e13486db04d9467602a82690db6453a8cdc041231e05328ccc06d103a465e4528798a32b10cc23f4397808a0a24115824c871b0e343858396818b010416f80c4a3271ee48c8c8c30fb5463e098812f0e4146361b383d4a317010c398873302a9429e85290a7091642a2852c48d092e42928c4c04302fe022a8b7c651094a45ba8c3c62d0ca61aaa8c2c22b0495460e3998390a3030e4439a8456a2ff015c21c84bd08f945f684b848f213d45ee145828905dd45e66f4848b1bd545de3ba82b30d55459e15791668193010417484e1019145be02a916ea2eb0154146808aa2e704b40a65171825a05fc0a6516f84da00cc240516d8b3e1674390516b830608928b4c41708360f4c8b3c6db0661459602b84a50115458e16f835ca2c31dd420b515f85ca45428aec3b922b71ccc1ca5159825a0e0c0a65157a2a2031c8aac6c105dd454e08b8224a2a3010406247e591861f92004c0550011453e1448055045609b2010c055051a00261368021011500060098009000201b42348793108f2304423514d8a8e022a8a5c76f0e7a10343c05149918a1e4441088b3077e1a2438051478cf61a0438083bf116e22fc41251458dba14aa8a1c8d3104145063c588d4a27f0eac213513d86ce0e5241bc8dd08521e3e3c78836a27705740f751358e521af43bb48238ede44d43c888c52262208c3c588d50efa1dfc37786790eed44c61e086f5226144e646a91379192208a89ac76f104223441e086fb0ef944ce1b183bea2630f0c3408776a25f1eac460885891432324450512d86da09b2895c433093e1cc422b512986761b541fe84250ef6449e417912591a62342891c4390909448603f808506b9) (ReplayFast.packedGroup 6 0x203c3805305851a09ba981c4550afd4b3e62092cf185d4c0619d8424a5ff155c2c052fd889e15f297dc36707214b8e2ff92e285cf0b9c35552f98dba1aaa97bc3cb082d4bd615983d4a5e70d9c39052f18572106a977c0a101ed4bb6159918ca5d70af415f85a8a5d3026c8a852e7848a0bba972c47b0a414b8e1ff91f2a5c31af43bb51e9a3d2165296fc65f08ba195a96ed1b70eed4b6e36d8656a5b310cc23e48678eee486c1e0479d90ce1e7296bc44125ab155c2be52d3851e09a2968c17f07714b3e2ef8a70a59b22d446a52cb85720cda964c09f01dd4b1614d8676a5630a5c1dc52658f2a1fdc12d525f82fe0532927c2b907a948f61b183c0a47740fc2c79042a44b027c07b51a7a31e053235cc6b9234d48463c287aca41f058c3e18788a3db027c07851c38a7e12f429051b1822a03d28d5c2990ced469e2228638a33721942c95191822603d28c0c2a10d19148e34e8522a2d310cc240516386de483a8acc20122d1455e01c924ea28f1db492f482b8ee620aa899c1c5234d44c60239180849b0a4c126512980a64b126a8c023247535266a48d509a9b0cf48e148d382fa466a464c04122ad19f633e914691871db489848c18ede44a245fc73f242122f636a91aa9177189c95848b98eea4992459c773226522be02691908c8b189c32248ad80aa3532452c297247922763b992248b0f00f42c3489b8d9646c244cc76f23d9223e0bf9158911704648b143c38ee60f0a31cc6250c7104fe01d813e847f00f411f4241807a090211ec03d0479112601f8448888f00fc223444b807e112a05bc039016d02e601c80b8816700e405940b5807202d205dc0390175058e026816282c301340b04165809a05920afc04d02bd050e01d814281b3012c06c40dd8096037206dc04b01b5037e02580de84bb013c12e425f809e097a12dc04f04b5051601d8144889b00fc2264243807a090a130c04f04c1050601d814088d70144235446d80a211b2234c05108d111be028846e8efb1dbc3be46478c4e191a3fec8c90ff9222646488888f37234c3cd443191a610c2442c8d3111d204646988109083229442047f5914a1fd23f4c8a50fd11e9645287a490bf229444c47b1914a1ec2426c8a510bd212e452884c8fe722f43f947c7917a1f1a3ddc8bd0f7520e645e884a901f20e44074801907220023ebc8390fad219e44288668fab22143ea468d915e1a32441c8af1159203645f880c910322fc445482d905a220a43fc82d10fd2116416884490e320b444e4863905a21c2428c82d10c5213e416884e907f220444d480b9102202a3fbc8810fed1fae44087ea8f0b230c3c2483b918620fa3c1c8c10f051fbe46087ee8e0322ec380479d91721c023cdc8b30e011276428849c886320ec218406d8f3a01b23cac79b00d91e4e3ca806c8f131e4c036401b8f12006a3c3c78700351e163c2801aa3a71b1431391d28dff17dc203819707821bfc3b783c30d161bec343878110eb235446488750ba547ce3b791f2877f1dcc1df43c58ee60f121e0c77307811e063b787808ba71dc42e9463b8c4a18ea31ec6250c7918fe312863ea557015c95552ad80ae4ab2954c0532551484e0299212a33b0a248ce519f80aa467a062c1190189465602b9194a3771b748dd51cd8da647328c6c775231946161449184a2e3010c8b8516f851e45ba8b9c04322e5032608d80c8a2bf02648af426980aa09a2135c05504d509b602a826c84e30154138448180ae1202242c057090911fe02b847e88fb015c23e448380ae120a891c057224509be02a826e84970114125512d80aa44b21eec77507b9032e02080ca818f010406342338c6208ca21fc62f087d054e0218152829f010c0a7414d80860532079c05301e503de02980f68cbb18b432e40f580a603d2077c05301dd03c602980f0819b01040664151808605420aac04302a9196e316865a8cb318b432c46578c5a195a124c045049109460228250a58f0114126424f808a093a22ac04708a9114e023845288b3011c22c4457808e115a22dc04708b50f563ba83d487af1dd41eb43d98eea0f621edc77507b544d63b69134a55f014c95752a18eda4a82013c045004d227e02a889ea257011c89547838f06006a576c30115d94b1607780a12587028c35552c180da04fc3dc8794a57f4afc1a2834916954afe5e5833b16f94af6240862f08761c8295dc721026e4ad295cc6a3057e0af439092b78aba157c01a52b58d464ad292ac175007e495295ac6a10152473a959d0b9218e0e7c80352b18d9a191a957c1150a164aa2956c509255710e423f52a9814603c2953c05300aa0cc2952d2a50bf217fc59552a5963617f465052a38d7608ec16352a18ee21dbc6825299a532015c2d1529f8c621a8c12682f0a53b1ce439d8ce8a5371b543668bc6a47700b4262923aa5331d1c2d185a5087611fa930c73124c149662e49258a5174a2c54b8c730bb2321294bc18707714a562e085a2a52706f40df8eaa804f01cc013824ca5233b6c0e08fa4a2073de488284f922054a3e84b8f5309f24262946c023004a0692945d28b0bc61774664528b956a17545655289a24a221a942c6270da21d0494248f791ee17944b9528785524a0e2029282a50b096432352838daa20863b68820a4fb010c023927c900f201c18552818e4a1adc3bbc76d0eed)) (q (ReplayFast.packedGroup 6 0x4752a1dc2b308360f52a1cc5d7148950de1b5918f072950d68df8687077d50ce1a482c6a8631d2432b51d58d6a4752a17c7910ff51c061ba83610e0150b651f8725148950ae36383f3271950a623391cd0bf2236442b8500a84f0d2421254258cbe0ce4373542387f228c2a10c53f240d507e9409414a83b113c21f541b881a44eaa02c33928095066389838ea82f08541ff8837237d50562ef8bb4a8270d9c89e838f02fe053aa08c71307b5503e44488a8a5134a2431c540da24a46faa05c6610c715026388876aa80f47143bc5405846a0bba98cc77526314ebe9d784528ea31d743a854038372076c9cc5401805e00a49b553ffa31e4fa29fec37304794d3e240847d22fe4d3a9fdc097021e4544063938f01de4fe625e86dd26354fde13393f58db60cba9f9d3df0f114fc62b693ef824e050a9f6c68f0d3a13a2988d3110ced13be277869509cd1f8608587e10a6d4fae1b682bd07b54ef6244842f02824ef422353e982fa053a9f3c7eb10854f96321825ca7c7042c3ee885d043e14dc0e284f1271d4f86321825d08de1fe642787f8a7bf1f0c3f7815f04b6071417c80eea7bb00e40838788a7b7137422a53d98c9a166c24053d78d2e1aa427553d5805e00ac0d553d3837605029e8c129035e05029e7c23908954f3625286510ced4f2e42787cc8a5315b421784468a47148c294502980a20134814480b8f2a202c1a753c987fa0fbc1fa8c0a908b111c42287a8a677021499d53c782be4f1600a825aa7870a5c1ad53c18e061c442c053bf8d1e1a74275531b8d824c6a9dec8450f811eae04987aaa7774d640a78733231d4ee62478796a76f02241ad53b5a27e47bc9d9c6b10e521dda270c4d909c21aaa9d8c27f007a01340b69196a72b05d4093858f02c508b60b4812703d2050406d87bb0f5d089e113909b045a427c24c9394a75f14fc23e53ad82661c829d1c12702814e860a09351115d45f611792c6a12b0a54017918f07164b1a3d3c28904d101a6034806500d608f43f587bf0f4e2bb609f800f01651d463a8872084bf04b40a7422d844e1d8c84d4227890e12342499097212a10cc22a84972132097c08d8edb022a3d4c047812120f202047fa8493212a011c24690970866015c24d909f00d201942438de31bca132426b84dd0a8211f423f85890e92190432586510d5641cc11693a3016e089c00a82290f4641b43e3824b258e058422b82b50e6a076c2ab80350e4204cc81d422d85820b0c836822d0495097e7fa8493212a123484b843300ae125c84c849b213e45f4034806b090e378c6f29205051e0a5414d829920e641b4841907904520e7c57684c909be135c26e8edb05864e847a9851108fa11fc2c486410c96097c35587f701421f2c07881c502c94e86032806b0602023c9d0825a95db0a3c8398ff50536420c1cf829920f2152c28685110a1e42747a9820d066a07a457653ab8a2204542a553a9825206d40a053a7886611529d1c06500d60c04047825d274302dc91f87f0a73b0264063517da2fa426c2499095091a425c21984972132121c9ce93a122564e8c9d2c53f08a94e8e21992ff08f94e869ce917d2136124c84a848d212e10cc24b9099090e15cc22a853f08fa11fc3a486130b4906762e6819ca73f02940d2539da2fa426c2499095091a425c219848708ad45f68be9099092242542459097090e171c9cd53918fd61efa8bec1811fea4e442e3876322f94e6e2198456a2fb13c40328487213e45f424a850d0a22425484e8f53086607a422984c909be3b6c9489399811e036c05a9397a47e1eb29c8c5c127224e5630c9098a72704fc9a88160a723121c2458491212e4b6484a47cf811e03720cec12b033a05843e387ce8aeb15d422b538f812e043c078477ba24a450c3bd538d8ee64e2c346882711b21dea9c5c6f70dfa4e268df9387a2720efa9c2c291258d4e0e149824a86eb0d841d58374a40b011c9025381882a03b420b537f8aa6153c664537da4ba18e29bdc6fb077d4de607f80fd20f54dde04980da8a77042c0808f4c8a6b14d4032853aa6eb0c9c20d5373892e39fa9b8ce751c36190c741536f8ad605029b6c6bd0e4e1dda9b5d2b70b494da639c91e323a219129b3c7130e3e16929b2c13700694d8e154830ca6c3127c8b4535f845208f29aec2db04954d6e18e811306a94bc61ed92f107ad4d660c08154a6af0acc1ec52cd8c4a4b329aac36f07b54d4e08880f4a6a31ee43e2534f8db21aaa9a6c09903494d2e04f81a4a6931b543c0534783b63d4a9a2c80d06ed4d0e39783ab06c204f609e8376a61b0d8498653418752109a99fc281232d4cf63d287bca67701fc1ad5337a32e4cda99cc1350ac200b40d2533790de16c299ad2b907a94cce083853d10b602da1d2c3ab06c20e92984c3fb05424c22998c1a720754cbe0cb83f111854cb639a8720a64721f43c6921d11b64c8a995c07f029d4ca636c874908f6195a993c40d11314c9634583c4a647101c3bf877d0d0e1bec1e25321881e4c7e36a877ea63b0abc199531b855e1aaa98cc36725724632430c80b10c14c5e95c83daa62b14fc25e92e58db24b92989c09700694c463a2865c978b1b545e2530f84b20c2a986c6270e8222da8c0c6d723014c2e32f8658a613035c36b830c8f371e6c46253078f2e1eba407c6a905e50f061b283c08e03) (ReplayFast.packedGroup 6 0x9cc00f802f006238947148753094a1d7c3b4958d231e435c85c8fb304ea42b4a9b90d10ada0934aa3837127e21edc3e0924510c619342d8558b8eca562aac6c65104d9562e1db8273005e562686d82812b0f4b1c8565465a8ca087a326d00700c600c47128e290b121634abf847d21b2193427895110e423d7c09a95312095561613490b8a79f01ac03393f10ada4f3aac1c1b52ad55606a9b90d0aaff1294240557d8a3603c291cc025003e129c91c557b899255e608b80c6aac7558c7af557781e23d7aabac4c909a2031c778557384da42e2ab8c1cf200d55be2b1856d08a64342ab6c10709a202d2ab5c0910169542e2458468a48705ac0e3924302c153b60b4950b29d955a614683b8aacf12a40455565811e03ec06d5563864e433aa4dc10301fa3bc4a4d8f5eaac307fc9fd555f9c4a38a40e281cf27f63d7aaaec097021e031aaadd38f0822532aaacc29522c9555e13c8275218e0e0c8565555813223229dcc0512771554e00f80250115007600e80230115552eaa5814e870b463c0a74379870a0de43905551891613dc29b4aeda47e2bb2aa7c4ad0a1a166423e554d829a552e8c5918eaa931d1c3a28480aa8f0de4963554583a652b2aa1c54524b1550636c8658aa7f0e0492f53d182e24f42a9ec38122e1026e04d809d0d5554ee27d81d701b554e608581011e9d54de2558456a8c30a24a30553589f2036aa99c1db06020362a98c1db26ed53a601d94e8aa5f00ec0ba849729d154b6217864308d554ae0fe92c8aa53023c26880b6941b283450885f31431549e0879150aa4b010408b808aaa47142c28a86aa8ef70fcc152877aa5171cf41fc83ab245646fa638d28b2a4631c42f285e1151d31c6a918aad0bce31c2a91c5df0bae176c54555218a2e14743554317862e0c843554529890e020c41e85290992031aa8fc58f02c10b360948373027d0b161628681059954762528651255508f611487f70fd608f419d825aa67f00f40b7804d09364cfaa8dc129036e05d4a8cc56b2a2f519c0a055158a324aa2a89c02d01e5544628d847caa1f146c8f6550d8aae16e43988582a74305a409381df036e4e82a85d351028154264259197000e11a28c9c21f23260502a83c49f0a364b62a82c4af0ced540e01f8493232d540604980d8a9ff0bbc17a8119018d53f62c78da69113222444854fb88423892a7cc0c1239d51d6a689474a9ef014c037833706b5537ea6f8e3ea9eb03f46b154f38dc637aaa78cd6f02ea37baa77c16929db049c0af54dba9ae39c42488e7ea4cf536c9338e0aa9d705e40b88d7ca9d3465c3de8140a9cf040ca72c0910165538e71f84231c494e163189384a9c3043407f8d62a9bf35cc1b98dfca9bb02141238154a9b70a0413d8df8a9b300fc01e8e00a9af126424a8e6aa46f08a491b54d58206042c69e4aed8f722bb2a69c113063a0d6aa68c02300de031aa67c38328fd5336027804b1aa9532e04b80f2a993532471e82771c3d5326142827b1c19525e2519496a98f379c0d78dc49ad735e42c78d6aa98b06bc0949254a98706cc6e854c182d63682648c4f70b163242a37c07728dd52fe34c86a10a5a14846d18d9d09ee162c64c85cd1b0552f60be8154a97705bc2c6925b82c2496c2d754b9825a054aa5bc8630b6952d63d0821ea8ff18c4a3f54b39b7236b41b98d6ca963144423f54af8c6a379aa56c16b02c152ae028804d1b3952a62118e30a94f15bc0de8a50a94b1c3c38d862d0c5e169c2d2850d08fd528e0718526a943108c71a549f8c62527614a92c6a937080c289938ea93320fc3ca54978c5a18bc2cc8480902f1d041fa928504b2205aa4ac4a708a9524e1cf8d86a8ef010ca3b54919c1636041b98e4ca91f05fc0aa548d8c5a2acc5588661155d522e3168a5b14b2198452b54898c5a333c66a866119a1521e6fb81b3037a51e46ea8d8100e245caa42d4730ed5520e72684231c7952066fd86351c8551e60d99478a8ff0a4c963547d9bba375c1b98d6ea8f739dc740858f1b4551e66ea81bd037e36046a19477825a51d604c91cea8e718b4a38c087010a19daa37c081023a045c94f546d88ce39e2a35c68f0d2e0ccaa34c5b1109621baa33c7c110c616ba420c84110dd51963ed87b9027d518e146826ca8c308ac124545f823245425c1c7290e4a2e0aa2ec36d057a0f52a2dc17d02994b4e32e92d30cad516636082f4a8af3c2c85a82c321b151563a7875b0e41514e08b84eaa8a30444964544f80a6083aa26c5530ba5512e39e91be946b28d4521544987b6080420d54398c5a1d24996c557265922fe31388bea5cb079c7a84a3ba5c2471c8ea4a35948e28f452286b1285a1ddca1c944d0d8e2334462888d224a49cc51a8a3a947311ec3a485a0946b180c52286b1285a175c2ed8a39146a12f429f85570b6e4b942be8a410882502c51f52738e7649caa1cca450d6250b451b9449147a50e451c855714764b748e65449946e512ca248a38a897171452286b1289a512c36387750b0215f4a288a410c5a1d14390918f14620d9c39e925f0ef21dac46c865f111a513aa28d44d0afa2914358944b242a2364446944f0cc228faa27c441285a18e451f544da8921cc451c544b8be628f2a24d4391479511e96e8778a88b1e2c3bb5443a43a23748df54418e660d9c1c7543f87f246faa1ec6610d8a))) (q (q (ReplayFast.packedGroup 6 0x3ecc0009077037a0324869803109461d4c03590db0076019c0928025003e3d7c025957101fa14a40458187200e431c2e385c108fa13c489890d1092a1e248cb87c30f7a057c1d5813ea263114c26484df27323bc2294c0fd2ae206f42518125006217142a4919308a615bc86840c9a00e00a47d9800120ee44c486a81bd095a1d4c03590db00ce0494012801f005e38947149529252e03e4081852901fa022c778815f1ebe061c3e587c5218e1fdc3dc813f06e20dcc85680c904920b54a9194cb05f2555c19493d2aaaf12b4270854aa52f000483b913121aa54a47d981bd00d6436c24780510ea600ec03381250f121f0c94b5529838a00a40e9957121b23d7ca83c513022a03c294bd29702bd4f4e85c864304c14a5e028806700d6436c24787531f6600ec8cb87bd024a04fc1b883ab252e431a898c06700d6436c3a98fb30076000483b810b27721f7480381bd20ee087c0e987db8c1e4362000c0010c224362000c7db21a6401c026806b21b612c486a8499030a1d4c7d9803b00ce3894714859109ee000425490d1085e11a4423884f0f124f743e68101212b3bc44578f5f038a4fea000c4f70b2201340338025003e54940458ef101f204449ee80011ebe49140f495348fb7401c026806b21b612c486a8499030a1d4c0338025003e128ca92808b1de203e408893dd1ebe4914047861121b207a427d80da8ea73ecc0b49006896312b4a94444383064aca126c58d0b1e4364a8390d280d73ecc126806b0ec6435a035c44300d61d5c2d687651f6642b40148025003e00bc863838d06e629442d48580849b1d8c258406b9f6601ac3a882f7004a0934258c56b21ad0936258824c80d73ecc0358751837a41da327c75121ad01ae7d9844300d6401c32782f783823bc2176c2ed0d2e0bda327c169215a019c0928029004a00bca92811722a2060c46482c1218e0abc1b981430f7a1fa49af958480d7401c25890d702ea12ac86884a521a610bc25790d5090e020c09280290b1e01ac42387c32a161426a8f84f109f24252221c443200d12267af957d21b1110e7d98067024a00a400f80311c4a38a40b4848921a6129432790d10ea6124c24890d721aa553c86c952920ee1f6c8b281872b021f2c3fb84431ebe144423f80f30c82194417c90b925660982221c1690926435c00f81250062124486a954f21b21294a9490770fb64594ac087c5005200bc7128e2908863bc406491310a12143c35582d5049544c600f9165094a00c48984443811e110a3edc1d3092243540328169022a046c7af8ef10376023c22187db043d110e0dd8065247e1ee405a844327a554a60c2811f2aa51d4e7148e250912434c32790d1094a3ecc0b4804d0076019c012802f0ea6555c03f80f90f121e5c3e187a30ed2558c83b9525023e044477890d51ebe54a4160824aaaaf05a4026803b00ce007c01891652b021f24aab9196ab03061483b81872ac7129409280312ac643642cc84812a2219447af92b32ae2057aab1c1d32a8a057c2c4916f2565555e0c29077094a042c07e90d51ebe1444898c5bf08f91d4e86b8e291c4a1224869864f21a23ecc0b4804d0076019c01792c706e20dac9f887bd232e460c00f80f922ca00bc1db92c68c9f12940148025003e00bc01895370b524b1c1b5873522621d4c39044899f6600a4012801f005e00c4244864f21ae0de486895370b524b1c39a858086f305a401d802f085e0de4a33c58f009a019c09280290f6e1ef442387c3232e11a4a8f80f909e2034c84ac1c52aed193e01792c706d6193a294c025003e00bc07c808b030e061486392b320ee0e7413480fd2ac51226246848921ae14a4868464f8ed2460a326d3cb08d914a6258802f00624b1c1b5876922610de69f88371258d01ae0b4804d00ce00a425784ab21aa43449ee85291de1019e03390c7050e436c13f90ad04f242e4139802f1c4a38a4035864f212901ae03390c704fe42b4017827300d64b1a126c1852a4901ae033836b2305019ea3390db050242b40178273258e09cc017946721b609ec85c826d050242b4012801f005209342d4856300ce04947128e2906e205241bc8fb30caa050c86987c110c601ac2e290d680d7401c03580670c99519e7128e292aae519c7d9555782fe462cac054678ed204e4012801f005e00a412685a90ebf1cc42c0464d8b1e16c2126d00700620934869875f06e21934aab8fb32a6e4344a33876921ad555e326875f06d609cc0178e251c5204c41c395570e4242e4327c64f04d9519e2c7806b00ce4fc42b694668c9b0934139802f21b6193413d90b92b131d1413653cf83e24fea3afc273005e56243af824d21a61da49e790d6ab031d4c8c74841908216ba9e7d00704e600bc0188e251c524b1c8568275217209b4320864f231e3eccac0842f00d6163c23688490f7220ec9e7475f849a00bc381875f0c9b09cc86d827b217209b48cf8656849b09cc017824d21b60a04856864d0e664b1a326c273005e093486d827b217209b43a28281215a3894714918f258e3ecc139802f049a436c13d90b904da1d141348281215a562c7128e2906e20de42af813520961934a5bc76721ad1936803806b00ce193424f90d10ada4fc4a5b87c08c9b401c033806304e60494018955308fa13c40728f5f2a621ebc3dd856b02850936803806b00ce) (ReplayFast.packedGroup 6 0x42c803812d2096071c0178f5f0c9e434c28484f90f5e20e417b846a8c9f15d401f90d1015e41dc0858001200e04b482581c7024a00c424f81b3248623ac2c482070c0e11f22d9c4a3011515d60338001025a412c80380af20ee00c40978131019205ac026810b038e465c3ef81b3043d14260499534896300c4000812f0262032405790770216401c0b5812d2096071c0268067024a389471485090f121f0c25890d32a3e193a284c001005e00c401f803d21a242b4a9b8149258d12c6252812500ce0004096904b200e02bc83b8031025e04c406484891de2042c0b581c7004a00bc92287c302be05842c4958d08fa4acc27891892a62043c7af40c9890e126424590db0192434a244c1b10072042c0b581c7009a166a064ce251c52124424b90d10962435a057c001026204bc01280311c4a38a40be80af21aa0324aa995251de2122424c8491092e122c86d90d121ae434c258c57527b21c82244c12d2096401c0888f5f01f212c486984f9091112c6096904b200e076c01c804d00ce049401884b121ae05bc3c492450f864ddc0b084f10b1211f2258d007025a412c30890d909f61226269940288971d543b0918e8193032430e90d68193121c0418001200e0134096904b00ce00a4018816f0192434c24f90d1007e0e2c22585890b1a436406f919710de15a42da444ba00e05bc09281610f9a218c2b485ae871707140ef81db09110326000900702de121c04180af21aa04b48258125005200bc2c780c921a212ac86d838b108e1f0ca8f81c503b63d7c17b80f109e211ba1c5d0070b1e05bc24388690b650326803858f02de121c0418125005210bc06488470f86142423440c9885e00fc803858f02de013403381251c4a38a43c493dd02023bc41098f5f27f643640e284f72a3e4f2ca8540af800205f4803804d00ce009400f84b1023e48e486b808b21a205bc24384af094200fc86d90d30b1e10bc064883d0f1215a405740c9805e211c06440af800204c40978029005e389471484470896132431a90ad258e05241c58721018e3bc4057874715551d4e0f0953481930bdc236406b8942144423e400180d6436c00090d709361d4c7d98067024a00c4803804d0192388c868856d29d242542c4858d0b1e436486980df81be128486a810b020e040483b8ef11ebe146c0fc938ea12b126ca8b4e238192401c03590db0002435c24d87531f6642547115131a32e21bc2d95095809a00ec0338125006216242c6858f21b2434c24f847d01be13c4286879729d2435442e956f1c4f132429b4e23819201ac86d800121ae1d4c7d9849b024a54623e7c84f00d91e763a286568a53433c1ce90c686f315aca7442f78c82190cab940c9a00e013403590db0002435c24d87531f6600ec033802f0192434c2c781bd20ee0de486882f701f2045c088811f27721e247788f5f21aa1ebc42384f90f9e11bc17c86432b090de600090d700d6436c24d87531f6600ec217837928ce42b49f8837106e6431c0c183b885ef3ecc014852921aa0bdc2e0c4df018d14a603590db0002435c3a985291f6516660e08fb28a53126c033856b0a51153e0e282248193401c03590db0002435c24d87531f66019c01480c90106128424f90d521a215b4aba85290b1a43642a7810b042641da2a7c00121ae3ecc2b6804d00d6436c24d87530076019c01791970f261ef441d93f1089a0dc431a95868a53013401d8e251c5216bc99b8869020e04043e1909484273894714810702023bc47af81f927f503267d981bd20ee03242c4900700d6436c00090d709361d4c0928213088705843e688630b65084e0648589200e0714026806b21b6000486b849b0ea63ecc01d8067024a00a4012802f1c4a38a42b581c11de24feca9281171ebe454406385b110d221bc3e1919702c6040422190d5233e09a426c931a8193401c026806b21b6000486b849b0ea63ecc01d8067005200c423e84f10a520324109879710ba153c86c850d2a2243547af957120ee0704778957b0a6d153e0e2800121ae1d4c0928025003e16340e981df03d207ac0b1907720963d7c867811125920c9c221808a84270714294800121ae1d4c0928025003e00c407c821301be022c83b90d90b1a077c0f481eb02c6412c7af90cf08860c9c96445298062013403590db0002435c24d87531f6600ec03387c90f9a465c43180df21b2163424d85b281bf11f4286951121aa04047af40c98062120423e84f1200e013403590db0002435c24d87531f6600ec0338125005e05840af858d21b21434a8890d51ebe04043c492452a62037c82582f904d242e41d09159219d00063a9806b21b63ecc01d8067024a00bc0188e251c52000483b80c921a6128c29490d5021612642a781bb200e3bc4026955f0f1249143e1816102be162423e848109e21b642cc826905f2037c7af80ed27f5166695987550cb1153e03590db0a52435424c800120ee032486984a30b5a1d4c7d9803b00ce1664803810b21a600ec03381250062389c711804d0f12465ca7487c30f7a04fc39785c121b254447af957102c2057c2a787430b260d843ce45c1821617022ccc10b0b32401c86c85c1809a074c2cdd1970fbe087a294c0c921a6128c000907700d600a4012801f006214a408a8511011611f423f80f3030e166c36d90c70cb20c9c20f90ce8a53)) (q (ReplayFast.packedGroup 6 0x389471491970f2a1e5c3de87c9107e1ebc0af866f2a620e7431a8f5f219e4344077912b08ae07dc8c7856320ee4f447d940df800200c404480130b1212241098289215a00f423e84f121b6008486b804d00ce553c06f951108d643547af904b09324c1ca9844898026008486b90d30b221f6a1c5c001010a0e2a235ce251c521d64064438b8e121c2c399873102aa04da130c021296d084e23e95410901032609a93ac8043004c2c4804d0002022403380310b1e163486990d908fa037ca8884f10a1a3d7c86a84970042412c0968fb300761e5c3d1885d025a3ecc2448000815f023c05740218026163486c858f21a600c400080890b1211f428690d5092e54447af84f101be0134033812503b64ddc3d787c70f2e057c01e90ad05260a2495940138042004c30f9076815f03ec05a4021a1aa00840b4816d02de3ecc86390d71c5238942254021809a00040408067024a00a401880211f6604b40978131209603240578213071605843e487cd0f8609348cb886327ba434401e8ef122a242b4a6e85630aee09821c5c001010200a40e281db2aed084e057803100423ecc0978131019204b4825804d0002020403381250052389471484f10426434423581610f921f0c3d891972a124f74a98803d21a63bc48a880c71ebe42b428e851709c60b5616a86aa842702bc0108fb3025a412c0268067024a00fc12687c902c214a40b140af80423ecc096904b002641dc0008081024a00a47128e29020e04047788f5f27f6084c8a8955d038a436436081610f9a20b405790b922f60abc1c580f2815f049471481011ebe041c7788e2500423ecc009907727f607140b087cd105a1f2c3fb81f7219e084c86c812d20960e84057838b89e21802130c5af21ad02be00080810052454404480670062532c17c82af04c22324320829508fe193a010c01320ee0004040808900ce049401880af0716041c0808ef11ebe4e3ca6581c503f207dc17c816121b2433c3e587c90fee207c425802121720e84130825b0c82006423f90d309ee542a010c0010ec20994010438b809a13843e287c90f7200ec033824d232e43440008125006212641c540af807601340008067024a00c42ba80af09c209348cb87c521a212643dc838ba1b60a5414d90ad218e0dcc0a185632a6d02be00990771c4a38a408381011de23d7c05793cf209502be0808f5f020e3bc42ba884b0fea13c40099077024a02bc0b087cd105a0e2c0fc90d90c03173430047618002019c1468289218e42b41b983b28717389471493fa815f04047af8065000202040338029038a07741c580ef219e434c17c8327015e542c85c801904b515d63e484e08a53071402680010102019c01481db07163d7c86980ef09161f3c05744e188d622ba244c4891de2134c0e0808f016912260408e27273911ae0e2801320ee00040cec08501020892057c46f0c82008485c92b30c860a6c86d4021810a02040448021064e14a2009c04d000202040338125005200c40b58013209604d4099812d1f6600ec05790d5021603248cb87890f92211c45781632a8a07140e8957121b2433c7af952b064e03c4a8790b9256613c4869829b0aea11ba057c013209604b47d9816b024a54a40de94ad0f8a1f0c3dc87d90282158c2b790d100020224018845309be3bc4081821e802705ac092818b038e52b43e587c90fee212c0578f5f036611ac86a848900ca138427885130a224364869846900260672270c1031de20844000808100ce00a47128e2901e60be4270949b219e107c863828d052642e485683a10eab08a412d44e1805203cc078820906560c9427080c68c9f434c2bac64321b5122609281b3248511ae09281b30216490a126c03f0922465a057c1b301fa04949214001824a0004096904b200e02bc83b824d21aa12247af80fd08d6435c258811b1de206c42ba90d32486164430690d88aeb02bc83b8001025a412c12690d508d6435c258811b1de206c42ba84891ebe401c0928025003e00c432785892a8611f2327c0fd248511ae2ba80af20ee12247af8001200e04b4825846b21a603f40b581c7024a00c40d9821f24861f642c4924508fa13c49bb446b815e41dc2448f5f01fa093486a8001200e05ac096904b038e013403381252a3e12343e491972a0600e48688ef1023611aa2bac0af20ee12247af80fd049a4354000900702d604b482581c7009a019c09284a1095a129c86990d721a2547ca8187c88913093486a80011c4a38a408a846b21a212c486b84891de215d43e2883b0c9e434c217955d092613242b484468c9f0454014803109421444aae847f2996136436d931b22a115d6000824d21aa045425890d7200e02bc83b816b025a412c0e3812500620584a8f85890b1a434c86c84a12a2112260009007015e41dc0b5812d2096071c08181b10912087a258c025003e0604256808a891311ac868803f0002401c057907702d6013403387dd0fbe1e5ca81848721ae0604aa9446b849a43540009007015e41dc0b5812d2096071c0148031094e554c0d9814708a617042648ef10206024417bd4b50169093605790770002401c096904b026204bc03381250062042c06484891de215d401f90d105ee043c23590d70366490c2c4824c88d7009400f81812acd0bde2ba80070962436c0188001025e04c406480af20ee) (q (ReplayFast.packedGroup 6 0x4a440de81bf1d4555de7c981b31f3d432e865957716fd565e02b8479006948661299218ab2b046c27055938cc23452ac8c52d09dd563e197832d0dba47b2ac6d1212b170474112558785320d72865c34906762f3283ed0cb083a107c83e558589a22a62ac0c0a7013213aa865d0cb08424212abec053041955ee090835caaef0d145a6557586da54241ee55738d6a0b2aab8c7710aa222d2ab3d5671a0955be30380ed0415559e2ec8ae0aac70fdc62251ff87fe17f48ff51f98dba47e2aafc3f92895556e15c841107b9555e1ff85f70efd553e04c80ca8f2347543c888a6a27b0d9caa7812d227a4e0c1c8554f86ce504c12580850526053c1c85547814e0692a0cc70328314b9e15892e6a84b1b6c19794250cb1551615c918c900f1b441a28806aa87038c291553b8e7a44948a191bf0d0e485aa9ad281118a450c89287250d6e219c1e186fb0d0e46faa99c6b70e4a18ea900c6bb240154b60d88428a4030cec900920890731b2c41c552985720d9c1339527848a08ca8a6c5492299547e15982eeaa3354249f5480784b2201c94255178d8e0d24945521b85524a0490d9216aa231ddc462914307e61cf490b868725b94f9e462868727cd20ae2fb81970efe1df434386850df220aaa87c4a508f948361a2920caa171ddc8db9326aa1300ac01781a4a85f1b541a288370efd4a8e19e82a1285e0b2a400d2a31002233a96ed2dd237d4a163309284a79b0a3c9e653178eea4c5a99ac7752669458e38f9162a8071ac4a0148418926210211ec27f0479037e24f80dea9ef01cca7b52b98eea4ae295ec057257944ce0299132a3531cf48d450c7892e431a85cc49b217120fe358883e90731ac441c52438256490a3a9c1010ea550a604995328eb317f43ac540180f250029c5c6d328511a0e341938aa53f1a4494f4d4d8d963532a25c6c728954e8e0b793a2a15b126c856450982021422a81c1012a69540624a952ca9db05bca8f54c182f25302a3ac04128e94e6607d9398a7cb09ec9f253fd84fe4ff29cdc4ab273510c63148430a7a704649e9517b894a45ea287c4a50a1d4f6e25393da88d7130423554e7821e556aa6ec2932a8d532e2558454a96f0a3cac6535f84ea4d7aa37c69128dd52d60ff950ea93706c4a7348bf8d9e22fa9aec29126b94de608093788a77043429d48bb8e7222ea457c169115d191639c8644915b0a2c456488f8086223a51ac297111528ce51a8a32a8d3025ca93546782fa097aa21c49f273550de08794caa5b3127c96c52ad89424ab28cec22b2339465624f9194a30b01148c2541b8dba03b419b51a98806510c8d4540b839e074c7b54b2d868a49c49d9436b86d62cb2a01d2dd28954fc60ba9516a7cf450c1df53e1842a109a9eec3f3032a510c1e153d98cf21a049c45229852e48a29e9c29105b60d729e8c29104910e1e0bf8155070e0e129d7c11b0199113624a8635018e454426482c1089a4f9c95953ad8ae615ec39053a38b1e04ac0b1536f8b1651a42c584f708d14bce026816f0f2d4ace13d8635045208fa94bc08901061b741ad52398c12168a8c9c2bb06524b0a8bdc65108fd456608a851303fe47b286dc6950a4d435e2de85a2a1a71b7429250d1825205d40db936ea18f13ec29b50b9850e05ec3cb50ad82f616d284ac11909c1417607d808f09f654ec803d12f0a6d3d7e0e495009c5306040a74e278d1e1a7c1774e23814e0294355450f8c96143c23f45c182361702596c36900692c76019824a8f4f08ac3d348eb892215a426788419082111a463c77525e520fe1a492e11077471c3744839868a1b9a416c62f0c5a1c6c38785a10fb7128423f45fb8bf62cb458e85ed166917ee2fd8ca30bea33822fdc5fb0be232b23e7c17d04490cd62bf857d0e6a45ca196c3350d3e0cb23e6c6cb06191d860db8f8a8ebb235489b83c08eb3506c3eb88dd2295098613084e48a5317f429444e7a736139a327d1cf225610cc390836d0069180631784568aeb1abca054529a64e506c3ea88da8a3b045c270c09922a1122678881c11f9d11ae06082b50151112e2b5905c8717231c7e742cd9efe446427c911484c31b048a884ee845b049ca7640ef82d24e8a06fd16d25b1019e0a794390299000600090068043173455c401381e203bc27882f927c100067128e29000205a40b6816f1f66431c22590d68003008486b874d04c2431c000802121ae02040338125005238947148013051e0a543ae90b9256642b48c780c904523ecc8258373076620643e193df02be076c7af401384c2431c00985890002022401090d70062389471490db0912084c14490ad01be4364235904b045a18d4868912b231e50dc7d985cd036e0dcc52a422d8026162401090d704c2436c2448001006202241098289045a0194235904b215a120432090c70102019c0148e251c5219bc44b87b90fca0e2c8c78fb306e60b3412181b505824544778422d800200c404480130b1212241098289215a00f4240864121b601340338e251c5208b482580c92256434431a8495293219ba116c0df21b200c4000808900261624244847d09e2436c01090d709c2126424a90d521a214449d78f5f0ac615dc0498fb3036e08b2270c0df21b2077c00080310112004c2c4848904260a24856803d09020994320847d09e2436c13090c7009a020403381250052) (ReplayFast.packedGroup 6 0x20e2338d4990ce15abe36385fd0e761de2251c4a3090147f61a291fcad5b1d1c3b556ab823a0d7299ed33d01dd06b604f81aca82f1b1c1a49416ad53063c822543f869247f2451c73b114550be1fe942ea78f03b48fc91450a86120291bc3450851318e1a282a12ae5315e39e943e9503318c62b85df15010c4e1458231062609a23f9c275246d1f1e3e387f3278d5a9e04780d8ad4b0b7c84a546185b25182b51c4a9008e014c0899228a7c30fdc9f056a182fa45cab4fc11906b95a762ef8bf6ad3700a4b4cc07f02994be615c92f8ad2f57bca2f4003a4b6000c99b5695832a332ab3ac12729d1595e25b868ca42f44dc3c592170d021dda37fc4070dfd55d615e9574a18f0404863475381261d4aa14c0ff285150060389400a9bb1cecb3a53f38e72595a35cc72b0d7132263588c88845f08bca6e5293809e4fca327c0570c9d004e13d80129f574a4c7d581c11dc5468e89b91a2ad27337c2ec8ac0ad1f021cb475691846209c2b47c07f0a953dde84d81cf1eed58be301962ea727049c9c9568d85520efa8fec6b323f91a2640a8688ad170ac41345325a26e477499256898d8e1b9292dc16f24b55a0e2998500874f013c02683a68e6b1cd42be858108a25a0a992d3250ba55a1e3b986d505521a32b42c15d16d15a0e0a5808a905711042c246ff8dfe44e441556818bfa337a414d21d11ba20a43c685530bde1e04b3fc6850ba559f62d28749232959ee2ab85b70b4616943818749232a160ab3cc195078159de36985f30f0159d636985f90f0159ce0868792acdb1b54b36564586ca100cb225671855e0cc2b37c7490db61962167c2cf05ba1aaab36c6d317494c5630193148d7f0a8419e86beacd70acc1aa5669a7b24b72164c2a1067a0b22a18c6db2861500e363940283ff07fc9a55667852e4622b32c367072a04b4a095345a68a232ab31c2a523514b7e25a86e525be1402a12c2b7284959868a09272acbf1b1c939565d9c4606aaabcc0992af14e2620286d505524e2236bc4b90dad596e076820ca337466c46b56598d3e0bcab2bc6cd0c914a0e15286bd25055956357868caca704440785651831a57f2b27c77b0ff559363699640a1db41f4876564ba26e1bf4450530f85420cec9875649808a010c1ca56478d7a5442969c47b0e921b64969500987fa50d27b0d0792012073c7b0530986764c22afbd1392bed59169ec9510a86b1b548df52018d8e1ac496e482585424802344c82511ae50d2341c6890d05590e1068209013e03cab20c6bd25b902de04780fb016d58fe1458354a76f020c9db562dac5a0f72af4ce232bd12046408882eac7b11fc2d1559f868a567ab1dc3450d961ba2b1cc06f006951960d79464abcf1af4970833b0542579c46656378c4e1b3c25c868ca6030fd4980563580ae4adc09b563385420cec35f55cf8136032a8a4c4eb2b9e13b233ec76d07da0d943a1867d22921ddab18c49b226158be29f8620ac5b0acc1f455a58c0e5692b15c18d2bed1bf634486fd077d58a60cb818d159944263719108a84b099ca1243d987ba0f641b383e8ac4f12642cd562598660fd45de513b842a44eaa04c7092811417624c905cac47126429b5621892644c2ad2c53f2b49587e15c841107b158761b3955aaadf1044ab7561b82ee166ab0cc04f00960c3ab0bc70b0e261daab0ad5672c27175c2f28acc8daf1b5c3465199a3320ecab08c3ab06ed54b61528349113a54b4ab9560f80aa015c32e47f584b61fd43e4426b811209aab06cb7106762ee2b05c45d0c9158262eb85e51591226e12c889a90b7216c29b5427a5c247bca1342f78122040c0d882f6a8cb04a40b89464ac030654b00560784a63532b02c6c90dcd577e31395deac07463c0a947878fee1e1ab00d5f71889503e39586b3281e1ae2affc1952bfb0fbc15483c2abf31aec44687ff2bf20b2c22080ab09dd57ee9cc82caabf31aec31c55f787da0f02323c2530c8d57d634583c2abe702640d555f188ae13baaf7c029029d57b60f98224abd7042c92155e9819206aaaf3c7ff05955796152889d0692209c8a187ff105e578eab981bf085157860ca8b34a6171b2c404888311364c2c8ea55df8e7e22daaeec80911060c2c373930b84a64c2aa93c3692a4d05460968150abb71e5c9f150aba1563d740f48ffeaa4f0ac4a9355b5897a56d2aecc2b704ce08ca273c4ef093e139aaebc18d032e2b2aaeac52709661a32ae9c4cd0dd1572601695c8aba312a431055cf8a8e115a644c6b30d5e3222ae6c53f2b9712f427555c9806206b2105d46904151afe05886bf0595571e042807f06a941fe83f903503be3fbaae2c29706a9570e12282f4898f3d447f981e9212110d621a84c6ab8331041a28b96a817502c80e81d71e59502e0e981cf1ee5421ea0590871fe207a47a7540ba816404c0eb8f2aab7f40dc84381df1fe156f60bf825eab770acc1b383df07b54bb61ef92ecab73071c80755b78972174a8fec6c923f956d629f8526ab670ae41ec55b189b6138c35555afa1c2173482655ad8e8e1692ad5d33b2b1556a604d80c6ab4f53fc04c82f4a81f503c37355a5897a47e2ad1c11901995686347869d09c955de2548456a52355dc0de9290ab3f1b2c373559d8e8a19628ecc02d23b155162089544ab3701b44288536ab33020c0438224a52355dc0db90349d47))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc4fa824d192e1104abd937113fe33bc6738cf10cc21abc9d9872d26f927fe4ff8be3a9fa39e24ffcbe30cc227fc65a84671c052f8e9508d0d1876343c67c93b306c21ca4aef49ffa54218cc3308d171886340c94083612bbd27d63168bfb17fe300c5f18bed0cc251b24f5c08701120ee205fc3b5076e1d9c05f824d0c5e115424f84a7090e020c03a8371192e011cabd87650e361a8c34887070b025c5c0a491cf011a27ac17a835d1cb637f47128d351ca6134c16186e3266527ae7288e111ab6394a05fc24d008e1d94350871b0d221c1c22885812e2e05244f585492c2602fc27549eb8c5a022c4f589f513fe198472d5735ae6a39caa44d4891bd14dce9b9849b093239ea9b9d3731d055d36247848d1d055cd673f86431c3152266ec86431bed325e3b394cf049a1c6c3838c970b02180264bc24d00ea1d9ca6780470eca1c6c38396152e6a325c30b8581291237dca3c8ab6992f127c25386990d421484ba69489192e39e427b8e84ae9b1c6c3838580ae6b0934253947f06fe394a24ac495093639b2b8bc17f2e2d55ee316863128c5334669c8d3f0ada347a4c5d74b2ab5257e4c589f504b2257a667d73515bd26e614b957a849b1c6c38387670afa5c6cba787650c5a39c4b0a974d199e26e46688c1f0d5e1b143a08e5b2ea2360466b876725023a0c466849302ea225444185b523a61b94373886f04ae0d3412657518702523aba7d61519aa5d3638d87070ece15f2a57d4af1bed5d2e0cf81a1239d356e6fe86a30d220334aae82c105de356c9af835b020213e43f182f9248a0372ba4c20107b5472631684af25892bd65cc83f715e92576351871d0c6218bc4ae8b9912be0fb45ce91c907b95d1e387871b03f61692b90c6312e415d1669c84d31cd55d0e3c59280ae8334d472784d11ca558e66938ddb0586375ab09c6310c5e01dcb1c55679b6a36e42118da8a9f30104b098ae12ace335c2ee814929f2323ab09c0412c26177c2ed8ab715320524a7c569d980a5a7452f4b63ac2a2d8ab9fcdad1b6a0b0c69155dfabbe232ab9ed61519ad5cee7108dfb058634cab9ccdff1c820dcc6ba573789be11522bbc5772e5149c69389280a95f52bc6eb5593ab26343ab9ac62d15b6198456a4cb18d8a1b246585733a8d20cc2b98c28f113d23a66fd8e491bba391c01e8179092e16d4437919700a2013c4748e451c1e0a3c8b2572f8c5a5cb604180810ced5cae145835cae5312a43005483a90637da661c70f0d321a8438e87150c5a1c1c3b597290b92186430792bd0a425854a448e851986325c2f68ccaae531c3c38385bd0ed55c9e38787070b8a1daaa71d4e31bbd5c96387871b0c2e18742d057238c620b64b90c291049553ce6fb94f31bb55c7e350871b0d2218bc38384a7095213ac2c08458ae3b13c407a571bac2a5222b24ce411c5a108c6f153198e66592498c57198c0a168aae2c11d2b8948b6256922cac8748548e893f2ac5b16f430286212c86045410650db8ffa20121ebd62d07ad3ece34790da8ea31d447d956438c0a16f431090d7041a1444b21571787020ee2b8ac53f0a455c4e25a938aae2313e481f5559808a5562468c2a111a15c3e39e83f924d55c3635e83fd286a0cec15091ef11b21ffcb85c1bf05955c2602b85aaa423484406d57078d825082b82c31722515c0e26984fb273116ce02b85b2abbf154caef430f897a14fc2924309861e1a1c1845701854a1014992c6d5104120a639d8828827b1cbc09e43c58bde154c4149325078a23543438780ab6f154cadb56ff8dde46fab7ec4a109015bee39d85fd0f015be637a8776a35f1cfc8d756f7898a03a429555f587e617bc39d8553032a174c41495f4acab1894b2a56f582260d6a3c8c6b50f2121ee31286b710f64a02b79c7252a214e1e1f9882190425bcc37a9386ade746fc3778820ade3100ca2556ef8d621dda3c6c78d11b621f490e937b87e64deab76c65d0cb210e4a8756eb8e661e9c134828d071d5ba614a824aa81b0db415e83dca3df1b5490491ef105e1bbca06567f9eda42240e7901490e7449443985530bde59fc93951af8d9e46ba9aac15329724d52b73c3f72dcb08549da56e387ea2cb2b34c09900694f9e36a83fd0f0121569f988550a0d4f661f993d92cd24f9c3bb56e18412027c10654a38e66011402183928a831504a5156df8e660e3c1c38394a1ef3f142b790f6adbb3d640f38ffaa2ab0acc1ef9154adb7175c2f28ab88fe7013c3f951efa5c247bc90456d18c4a5b421acc6cb2366012c1ac56d987e64b72b26c3f92c995b5e89291eaadab5b5459085ef163d5b562fb85fd19715b4e086810705955b4635d9180ad9f0ffc1fc8a0aad9b0ffc1fc8afe88cb11943c156cb8d82139244cc3f911314c7e1fe931ead9346dc3bf56c7834e4e7415982f2ad8b1cec804537b8efe1df4343937aad871aa428b83368daf0aa436b56c18c0e148ab5fc5f323e51bee0c692dd0df6219aa9ac3f32a695af68db9280ad771b1c3bf56b9854257f619e87cc86b30aa41a2928106b20c32983c661117d46ce1a286cb0eda1abc31283ef05524a0446688c5119e2024441868d22861e3c8d993632c76567cafe8425085209ec08084f50cd64ddc0bb9306ac8b1cf4b2256b780a2013c9f956b588ba094c9f956b38da617cc3bc56b1a38a46faa4cc8cd1106) (ReplayFast.packedGroup 6 0xf7c52f821515f12e1e14c834e93ff18b4318898b851609b23d9c98b00aa1eca433cc0525022fea126c24d1bb91ece34c86a3082248bc4c5430786722f0c5e7927107562e1c1ef835685fb0c3c1f19615061e007cb9180bf0e361c74316870707260d3c4f991ab28e61d8c255857d04be053c5e682fc803f0c3c05f86990e361a8c38e86310c5e1ecc953801f10c2095c4338307082e27fc19881fd03ee039cab38035026e58545e6c3e30292313cb4a8ab693ff02fc387870713e6520c2e5c61d0ed50d3e05f8c3e860f0c3c3d9825710ce0f2c00f834f017e1c74430969d0d461a64953898b017e18c41ef8bcd060e39344f996e913fd0c1e05f8bff290627cc2e5830697ff02fc38787070c3a1dacb97947304492f3651785df16e9172e21180bf0e3a1c1c31896e907260d242e58b40860f0c1c706498b8e3a262a12bc0bf0cbe095a59ec5770ed52186a51896c869f007c6028a030d461a643d992a7061e02fc3168631069e21841e5974b065e0cccb24826d02220214112486187be2e0457080bf0d321a8c38e862d0c621c1caad8b43042a172c1c9914f04960cc4040808528d2089493d45cb8712172ca349639102704443e745cb8d321a8c3168631066209b40408085044a559c29acd8703b6353a1a7c6a30d321ecc953801f180a02fc38e8707061e280c1a783930d220f9417894f91a090d3e3518699254e1c6c38e862d0c6218bc8a7838906620cbc20b80e703fa4d9212bd7272e35007e31686310d461a643d98257066209b40428081061e0dc45e68bc9003e0d841a782250e820eac35186990f660cc412980bf1ab237741d181c910262d0cba18b3884af0c3c3d98371179a2f2400f83e9069e095c1b883ab0a6a333c05f81b31bb914d632f80bf0e1e1c1ca3782250b961daa1a7c62d15b62cf40c78cfe84af0dc418781fb0f662f341f4832717922ffc1b880bf07560b0435186911c423934707949f04ae0bc4aae938f099214fc2788e47021a14d4430834e97ff0dc405f8bff293e30feb938cc297ff0c3c3d9801f179a0dc45e483e90d461a44178955d021e4e3c29f8c3f17fe2d0c0d993b4987f02fc57083ab276a58547108e4d1bf60844084827d28e61d8c4744bff831e5b946824bcd803e062c1b8830f0d461c741ee83e2803f0dc435186990f664a9c18780bf0c5a007c5e4832f066637048a781ad2e712f2620883e2803f0dc435186990f664a9c05f862d0c62007c5e4833104da02148b983ab1b712f260d68dc1064e0bf20d6c0430c6218bc04f812d0069007e1b887b3061e18c40d6801f010a4b1c5e641ad86e202fc34c86a30c5a0ccc198914f1791007e35186990f664a9c18780bf035a2ffc00f41ad8c5a06b4022914f239e027c17e41adae7252cc1e581ac803f4e3c1b886990d4618b4318801f005203c4040826d258e4a7c19794b307960f9a5ffc3710f660c3c34c86a30c5a03945e6914f065e02fc1f182250796559a5e6c371061e02fcb9c8bc9a9662dee1e583e2969b58a4af08a1890cf1a64351832f13e6399a3d9c1fb0f662d345e78bc30c5a2f2494088cd110650f45e647b390ce07ec5e7862d0c6209c418780bf05820f7c5238b87075639047108e0f08360f2c13b8db91b2206cc9da8ddd03ee356407f94290f660d3a433c1fb179e2f0c35b8725173a0d944338a47032a2ef24ffd7332e7527d6b97958693e718b4318895f851e09b2187c0bf1c7e0eac05f969d0e3a38fc3168707071e453c187479b9b1a369c3218d9c85fb36c46c1839f1b710936a498dd883f718b431882f904e207ec20a8e1304b23454316863105f209c40fd84151c260964684921b049907ee05f86a30e3a18b40fd82fd07b6257c12c8adb0f360b7cadd8bff075636e40dc8d3292bf18b431882f904e202fc70783ab0e3a1a8c17e83db12be2b6c56a8a5f0da20f7c5178ae111265d0c402495f8c5a18c417c827105fa36c438e86a307b607ec3cd82df037234b23cdc1fb05f20d5a17ec62d0c620be413882fd1c260f2c70842fd85f202fc316895f04b227ccba5841b1c820e7c6cb41fb85f202fc31681fb12be09644f982fd2e96106cb248e2d28a20c046ae42fd85f202fc351871d07ba106c17e8e21060f0e7c6c742fd8e3a1a8c1ee862d04b2342405f830306020bec19d8b7b2b7634545ff876d075636e46ac82031c961e6c67f41fb8c5a18c417c82711c26383420d8e11079618b431882f904e236c468c80bf1c1e0eac2118dd903ee07ec6aa8e1d05fa0c1c86595bb17f630145fb879b8ba221ea311d47700de1382187cd93073e3842126ca8104b22e7205fd57b0eca325c933824d008e1c3c38d862f017e5ca43008459288601d424384a72e36387c7058e831cf239fc027803d061e188c2d08e850b1613dc65146238c2e37dc0bc810b232e5854918430f9cfe132434c86a10d2218bc290830f0c2e37dc8a4817928f2042caed40bf849a55ec3b2870f0d321a8438e87150c5a18bc3838563017e1d9c4f584550992188c278853f0f364af429086170c0e27fc4fa8bfe93ff4dcc9b894892e6a53040858537246616d24facc3f1a2a344c59e96e715b51e6e30192028c4727ac387871b0c5a18bc23f85a70eca18b44f5862f08fe27d431192a113fe30fc6848d1519fe33ac1b0872d2502154c3a1879a93ff1d9431689eb0c5e)) (q (ReplayFast.packedGroup 6 0x118469c81b517fe2f647184bff820a11bca724bd98f62379c1b88b8783064ac23d8cdc508c234e458c8019247e526c160846f137238c2230cdc502522f3458c80190f722f646f394c702e204fc1b8947f1c0211845c38281239239c2230cb190c5a18bc243806508c61da4738848f1b36118473487c908fe1ec427885112a62357a5e6c04f17992f6658c80190f72186c8688e6c970f393c5c38a351c612e1e6f381711b8a00ec08487970f5e2e1c6af8f5f06022f36abd8e14970f010409c871b0e3a18c43178053012e4d9258cc13915f31a8438d86910e0e161457ac4e518e125b60db81c11b8a4e7469c4849822e16ce0c195ec8a6b04448b5446f8c620b0416193831c01104e0c1958a81a339ac0868101020e25b47184019aaf61f1409c803b1c2a013c6cd8169170e11843c980191cd6041c2d98d388033006470a8d9b02d22e1c01d804f0f8a11843c980f9024e14d417c80f90f8a212425684a1095e39b47348e7129da163c32181c501a211bcb8e8d5e803338546cd8169170e00ec02787c508c21e4c07c8139082634e42d980191cd516ce38e8631021a04040858e311abe379c14b935d12ba060c8ae40198f8a11846cd8e150fe2212429a84ad094212bc7368e691ce2163c9f28643003211b229ace151b3605a45c3803b009e1f142308793024e1c3c38e87150c5a1c1c29a8e6d294a4af4734939529da0e840e28e5f17fe38c40848bd88a6b38546cd8169170e00ec02787c508c21e4c29a84a30c1a39ba29ac12702d222bc0b183a11cbe2ffc71881090c36379a230cd9b0c5a18bc243846108c61da4738848f1cd211fc240850d0a2216247378d5f03d222ba231c4870e1e1c7438a862d0e0e14d473644139c2a366c0b48b87009e00ec387871d0e2a18b438384630826021c0c381831cda379c081879308c214d624694a50a69118e3d680f90f26118408a811f1abe379c0e796a688c3313c73544139c2a366c0b48b87024e013c3e2803b0d321a8c2098e310b66357c2308e5f065e0e84a7781c503ba4b246e244618b66357c0828793090e1f14387871d0e2a18b43838af502c2162425192bd1cde39a4101848b08c61184735851316312bd60e28af51cde074c5ec45b3820a1eb4b5381e915ea39ba209cd9b0f5a104c6af80fb179a5a9a209cd9b024e05a43e285b31cbe2ffc20981610406128c73745b39c2a366c0b48b87009e1fc43e2803b0742096ca77822903ba07ac7008dc51cde01142d9915915f21e4a209c297063a0ee49ad84132a5656ea627c49729b61da47364c3f8c3e379a61dc1070f25307e085821e970f09ec5c34af595ea307c6af81cf1bcd2bd660f8de70212071c3c98dc522b239aca5a8af489471624316862f0b1a164473684a31cd1307e30886151cda39ac24b967297ff07145e68d5f02260c74a958dc5038e2f668b58de6979b073c0f48de70c2e39ba5c4c04f04f61e4a2d9c2930b662e1e3b28e708b671254a6b848f024216cc73445cb970e0ea438787070b952e1e08e881905f20a641ad4af9820e39aa40cc81902ee05ec6f3861d1cd9206640c8b8915f209e40278631170e4d749c28d3906e200e48cc4b87809e3804a6c822924c92be63168487235639c4a6d861909292bd62458e6887231c74383972307224e12433c127258120664338e01045227a471888190fde0d3c6cd49e98212043457a48199032219c700806104f227a46f38af91abe03ec69c8b8728be00a45c483b306e20dcca2d8d7697130e7c6cd4b8785be393a57cc9e91bce1f8c4338e01045203e4351871d00a62be4160935f27fa0dc46bb8e4f02fa06b459cc3e3044a07dc1ee4af980a620644338e0100c209e4351871d15f2397c1cd83b31c9e0dc41b98d77035a0f741f04af9863a0d5a433c8671c6203fc0828d5f1a72393c172946895eb379c30f8e6a93d303f4081896d9c9e357c69c895d812e0312474d4cf28fe35dc1b881bb02e204fa433d7231c9d14d695e8e68869f09e41cf825a861f108c6f3430787f22e2217ec83723c5095e07e81091aad02fe29a807d838e07246a3401f803e27cc1a7401f803e01f412b82fd017e0fdc57c83ab1b220e84707407d803e0bf403e8257017e0fb45ec83ab07c638fa03ec307003e0fac4ae81c504ae0bf405f86a30e3a1a4431683d50f660c3c03e8047008a01044b683e907560bc4a4091ab1c990c1e17e83f5003d095e17e801f07ea095c00f83eb12ba2bd212bc01f07d61a64351862d04ae453c197972125da0bf400f83ed10cd095e05f82fd003e0fac34c86a3060e4bb41f68867065e27cc12b486798c231a439286b70c5a2a0419c8c670cc21b1437391c72ddd0c1e05f871d0e0e0e4c1c7801f07d61a64351830700aa27fc19981ad07ba0f92183c0bf0e3a1c1c1c9838f003e0fac34c86a3065e0cdc029830690c30fdc1f68b08861f27a43d98b38860f06b445c83e484af095c726841d1c790bf653a8c3b188a0d3c32f9281119a223439286b70c72110438d87070bca1d8c2be8c1e803f007c53a801f04eb31140fdc5df1865007e00f89ff061e5c8c0fd80bf0c5a0bf41839615170e21847208dfb1c1e0c742088275069e19dcb9794730ec612bcac588e92a72391a430c1fb061e007c17e8307067202fc38e83ab10c21ecc5e6842910621e2c43383df13ea0d3a5e6c34f13ea) (q (ReplayFast.packedGroup 6 0x5f40fa80830449118e218812d0aee012c06786990d4218b43178e811be639f429384970202465473b84f908be1154a3a84ab1a823a1401c84d30a6e396442e953d2172392a22fc17d22e604b4350869109d6560431181ab034a07cc9764431825a10c42b18577009618b431784a708aa137c22f91950c263a046a08df31cee00e407d817d091a39648b9953d0712392c704817b04fe1e6222fc62f094e4e92218c601010e053a0d6c5eb00161c3c34c86a10e3606b4a3b809900ae5c242e08521004e268c4d285ef003d06b62f5800b0aee1a44316862f035a129c22a95cd232a20b430f8def1bd213fc187c58b05f732642ef8ca0835b17ac350800b019e1a64348862d0a4e13ac8ca8019004f13ec27f8e728033006463585e7195500662ee85df18d9002e00c800b0c3a379a010d3970165002e00c8619035a371422f80211abe009c73781d7001635dc09686a10d2239ac27297030861009e0058d77035a371409680211abe006435086910c2218346f384e51b36117c0e79475004d06b600c860f003218640d68de7036600846af8e6f0b9a1a8434c8e6b0a4e13ec54f41ad8c3a0062013cd390042357c00c860d292e39acba28e6909f24e62010c0190042183c737402185f61a44350802109ca014c0058d77035a37140dc802685f7014c0058d77035a37142e686910d420084272955d2e8a2a3a010c6190033002c6bb849d003204b46e28021036630fa010ce6d0e36002c6bb8d9b093a0bec00c812d1b8a0494231870f061e379c30a8e6f0b4a008217dc5890b1e0bea187c30f088705bc22140198e0e1c6c2be800b1aee12742318d9b1cda4fa40a78de7010e0c3ca5280d11cd2163c00c8dc5025606cc55c925b0bae5a4a00cce6d0e0e1c6c2be800b1aee366c24e814f010e52940688e690b1e05fc721801927d2379c231816f009a0c0c22f8d5f120e03f4898449d8e0e1c6c2be84958d221a8457a446f8e1e1c6c02b85a688c3014c989445f801635dc0df8e4f1a725a94a9e8e310846390a218d4751a710f8699f9230861f002c6bb81c7039e37146af830380a606b217dce6901a318b431796fc802b48fca72400b802a390c17d8e31061e0c0c69c811701a2002c35086910c3e13944b6430381a2070400542fb81a2002c00a8e430c5a18c417d8d3903760c0c6f342fb802a390c316863105f60c0e2e5898b1c290bee068800b0f62531a068c0151c8604e4141827f1c620e44700400b8016005472181731b36049c17d8d39060604fc06883e086070054721863106e20dcc7008e4f05ca093a17dcd9b024e01340058e6b002a390c0b981390076346c318810707c204fc1b883731c020e441cb949f049e38c470a8e7129b60b041cf86e322ae30dc4058c41099a0c0c17d887a87c3049c0268e6b002a390c0b9803b0c5a18bc3db87bd0f86465c24394db091639a4240858902c60e7c4f98e14846f18c431780412cd101a6145831b113d009eaae8d388017005409c871d0e0e002c1c983911c62390c2118c3e80170054721800b1bce52a40058de700d2371409480151c8605cc013813f0f7a1fa409c83911c020f8411b8d5e87c318b4318841f1cbe22b418e83571c2a0b049af42378016379c0348dc5004e03f40e4946480170054721800b0b9627fc70a400b88c238040348dc5025200547218173004e04fc3de87a51c62002c69c82c307c1002e71884611c02047c0348dc5025200547218173004e04fc3de87b90f6e0064296813900761c6c31687070016286c4798a5914ae51a48a8846f046e357c04687830b0a03fc52a84bb14a2465c2e7856b08be10c424e400b9c62118470080691b8a04a400a8e4302e6009c09f87bd0fd21ee400c862d0582090c9af93fd1c2a002c52c846f13e639c2237c0151c8605cc01d866313d21e4a230c0691b8a04a400a8e4302e6009c09f87bd0f4a04e43188391049e38c416083e11a720b9472743e181220414059402780d2371400a8e43003205cc09c803b0e1e1c6c38e87150c5a18c4317870706e63804727804507224b1ca4f8027049e0b9471880891ce20b0469c810529ca1e8c9dc8e6929624aea034cc3f002a390c0b9813900d2042408180fd1c6234e46af83912d4a4564a6f8e6f1b36128c0e9939280d300547218173007618b4318841f0846393c72f8e312e465a944568e011a7238541b9822910320be41ab82c100d21fca00cc62d04e60a1ca828e70802b006491f8b19092a38c45ec8de7037a04245ff817108c21f943dc84211cbe393c1e583e109c2457c1608e0107c60dc42c38015027d0f8623084951c622f646f38e4f0842397c1e58109037a05c400c87b9247e1a8c3488d3908de02cc576800f06e223a417883e0989f13c42344bff8236045469c8d5f08de023c0594bd98c3e2c6224acb19092a06f461f449588c2125469c87b1ad4a393a24acb19003248fc5ff84951abe023c3d880b2892b125423080190f72313c6f3817117b1313e0c181f12b152ffe24a80190f7201845ecc13f024e366a24acb190242118424a810301f6379c9378d5e892b006491f8bd90166003c3b38494979b0c74a95449586e251fc7008b19239239c41408bcd1cda12540ba837897b32c643d8c2c1137111865ec87b11bce00646e284611a7206d40948b190f7204fc0ba861b1cd92f6600c923f1b8a) (ReplayFast.packedGroup 6 0x46543178de909f213fc6f58df3094e0bec30084551a4e158c26480af0f4621b429c85771bde12346c3858f02de16c229cc71b0e0e14e206ec13b001603742c38de90f3e18bc24f84550992510c316919500ae033c34c86a10e361c1c6f58527292e37bc24b87ad0b0251dc3318da88f5b1a8434884ea8f3f18bc6f4849f08aa1324316919505f614346938df3273207a46c345878c3e033c00586990d4218b42c386a10d32033c292800b0f3e1eb400584ab10b318b433b47ad819e1a643518299051e38cc70b8331060228da3cfc0cf0d321a840d685251cf218b442c41ad8d321a84316858681bb04ec067800b0d321a84316845d035a1e7c06e87ad0a4a39fc42ccaa310b22a82474c70f0e0e1daa3f9c1692ce91eb622e87ac8fcf18546a047ad8c5e129c22a82fb0d22573430a861b0fe5037622e84ab01ba03ec07f87ad05f6133469847ad8956033c34c86a10a4a34f425d89032a4a0a6414787e71c6a0c0470c40dd88ba033c474896d01ba023c4c540dd819e11744b688e90c5e12ac22a84c901ba1eb491f80b51317187c3f3c4ab0d321a8435185251a7a240c25d8a370fce54924b6c4ab099923a625582f92e62187c70c8301099a38d23cfc62d0c5e37ac25382fb0c02115469384c90072023c07d80b50f461e7c92280dd05f223a4b988dd9060246ac6ed48e98f76158c6fb88e91bde15dc479cd6f01de361a474c48f00961c6c38385ad217216046ee94cf1bae0a04405d2f31b0d1fce387871b0b42188c54e41ad88ba122c09d800b035a202c3f9487b8e3618bc383845908aa12a42c048598cc22a92405c52d1015206654f8a9b0bae2a9a405c6a108ba1a6406785250e1e1c6c40585a7153a185c311480b8f06002a3f9c6a10d32033c29685250202012c3168da90fe6361c5508aa3120651dc11b8d6f024a05a440584a92e52158ca7482730cca19dc6fb480b9ade1c6c38385811bde15ac54d47f38202349c04784d310b602d23f3c28f066106b6350845d0d32033c2968525035a1ede55387538bb62a7a0d6c45d0916040429b8859248a06b428445cf822e1f3a0d6c6a10d32033c29685250d421a440d684eb151106b60e281ad022e12ec11241ad819e02fa09dc0cf00161a64350862d035a04ec6d4830f05f637ac08081b71ade15dc6f784970b9e132433185251bd213e429b8859248a14243a9818f194a329c00f8cab0f571adc39291e48cc70404067862d232a13c429b8859017e1eaa2e7c2fb1bd6033c34c86a10c5e115424f85250f6e37a2187cda90372349a09dc1ad0276002c06780470d421a44316862f0b9e46543318075090e129c25492b509d6049422c85630c2e188c3f38dc71b92374427c830e8fcf06e46908d3f03b6496a3dbc4f900311ec62c793368cc71a44350862f08aa187c27544bb808e1c6c3178087010a01c403f81850c0212ec22a45cf8d421a6406785cf0a4a185429545cf8d421a44317849f08aa14fc275413b819e002c34c86a10c5a0bec09d8587a32a4d843018526827706b430b813a89771cd438d870708a216040be9553029904ee350800b05f61a6406785250b9e12ec09d8577061e161c26480188b0f1c6c38785a10d421a6406785250b0e39cc73a8663225e431a2c3c5871cf6162c2e68c988b0f078c3f9430f8e361c3c2d086a10d32033c2928dcd061e371a09dc00b09760bec2e78117009618bc3d884a9030a115426487b71b8e37246b68101091614dc6de885d10b221443f392450276153ca81413b807602340089151018a0b041728db51b5a09f42c3813b00d91fce08085090f6a2144aa847b783c606dc6bd8d790202122c80385088f631c1c387871b0b4216043d88d7d036e37323d8c6a10d32033c29287b11b8e37246b6856b19211ec63508699019e14940db85cd1af2162c64c44bb9ba212ec0db8d7e8977374472c8e7705f639f424581010e1e1c6c2e7862f0aee168474086630f6a214429b84c908aa12ac25d4663820254c4a5f44bb822e1c3c38380c7005212ea2e7c2fb004f18b427891950c2e009a25dd53f0ed50bee31784a72e6d06b6067800b0d321a8431681ad0976173c33180990b82149c8ca80270e1e198c38d862d00161a6435080cf0132170429391950b560bec316800b232a188c3c1c5c52e510bee34c86a1019e149c17d466380161a8438d86910c5e1c1cb8f860108aa160430d84ea804f009c73e84f91ced188ea3d86230b1616346ce46239cea16446d045cf897606b40058d6f0862574438d87070c02172e2e28580886318bc253845509be10c225dc1ad00161c6c38384bb094e180429cc60d0b0112ee30b84ba899b18b48d544bb835a012c00586a10d2218bc6b78deb020212ec2549729292e11542b191791bd2361c26484eb2b0213e40b481271bbe03146ed84cd10ba14e43b194f2899b00ec31887bb0f2e050c139827d06e24b1c6eb44bb835a033c00586990d421c6c38384bb0a4a1604a2144bb9bd637bc0d6800b0e1e1c6c3168707232a37a427c85a71b0e163c64e84632912128eabd876a88c71c6c31787070b0254da218c1c11a4d06b600580470e1e1a4431787070aee04b40d6843108c6128c25d91cf2b0211542558ddf2a7a1daa25dcdeb1bde033c34c86a100ae11bc6c3852524ae37a2251c6a10d2218bc0be81f5094611548a984ea8947)))) (q (q (ReplayFast.packedGroup 6 0x87c17c87d90fbe49149bb84f1232a06b48cb803d1c0a142470141ad84e6227c93341438392491a06ec10b29e902e66ea8e7f1b4e57ac013cbe31d05004e00580130172009c30e84bb0222089406e870f0e3618b40e281f103f216949b0861f26e6050c311870f0e3616940a28e57030e52fc6cf41438c461c3c38d85a51b9a371c6c18dd11b9205140b7925b002e4dba06ec6a30e3a044425d822503ee07c41ee861d00a6011c38787070ed60f8c1da838101160374b8f40278016009c00980b9028621ec6a286990e361c1c30f861d0c2e358c6b285811ace56d42b594431ac25c9464841438c5a15dc6b281ad26c235840a1858b0c2e359a0d6d7250c3e06b20a1cd690aee359424d81431aba08f42b1862f0a72115422f83551a95117e30f845e8a73158c2bb8d6500ea129c2288d6306aa352ca3b8d1d09a610c65468c7d0bbe31d21aacd470256077492d423d8aee35940be870f0e36510c0a794671ac204946a385a71a96163c0ee925b028b5b6cb49414382fa15dc3178143047a08942b1861f0c2e5d1c0f984592886358cb8a8d671a96358431185cd09ee32620a1c62f0106198a05cc013004e002c31784ab2a6e11542b180b90ec6050c29c8145047b05f46b282250c3e185c0e281f31ac606b46a38d4b092e188c0c3c12b24b5051625584cd1aae1d946ac841d1ab9050e005876308c502e6009861d0016004c05c84630222014c25584cd0c5e1154a9b80470d421a8c38e86910c6205f4181920509d651a414a809705de00d40a48b388173187c009c02700161c6c31787071a9e004c2559537017213343b2814312da16020a1c00b004e353c05c8013095618b433b8ddd1bb635bc0b9862f2a6e158c255845500a6011c35086910c620a3c14a8dd91bae51f42758097006a04940a187bf292608f205cc62f002612ac22a953700a6011c35086910c6215dc6f780b91bd613ac24b810f012e00d409281470292361c902949f02de09cc14d828f0532375c6ee8dd91bb600f41cf8229021a4a4a05cc62f00260c0c6d485771bde12ac22a84c90c5a0bec09d8765099a349c33b8de91bba376c3cf81b904e60144246817b11e5004e0298013094e04540a280b92cce061a05cc0b9002605146fb84a70c021c6c38e87071ade160421896a328fa0e4ca454145894e180417d80b91bae1c6c3839639028a35bc2c084310fd1051617d8d271bb6041405c96391bee18b409d8de9091e014431784a708aa13246eb82810aee0c0c6f78da9037219c48ab40139bee02e46eb8281007a37ac24c81450aee37bc0098ddb29e60434405810d10ba14f426484d32aba349a009c1450aee1c3c383876b028a014c6f58355020e349c04b8d870aee37bc05c8dd700d237641148113060637dc24c86a30e3a18b414b9189093e37a4a44858f00261884101801f1bc60f741f98a8086ab02e46eb80691bb208a408981450aee37bc1818df71bd61264140803d00a6011c318862f06aa349c04b8035024a361c0b7929307420e7c6f18ddd063a4f0a1aacdd9009e15dc6f78df71bd612646eb8281007a18bc3f9919710de0d546ee85c708b2158c85645c781561eb21aacdf70932375c1408dd9009e00f43f987950fee02ac11486a3052e462424f8de929124f942e382f92e2e51641aa47f38aee37bc338c16f1b0d171e6d4862d09a606e454941459bee37ac24c8d6f028a349c08386710b8e05cc0ba8ddd2d4637ba2e3c0b91bae01a46ec8229009e37dc140803d008e18bc3c9923f0f721fcc6d495830b8e4ea23f9c0691bb2044c02986310c5e027c01a8d87024a4a4c1d08bcd1bc519c66f581451a4e041c6b78df7093202e46eb82810d461a44a79963905e225146c381c102d218bc3f991570b8f158c2648458828b35bc0a2817302ea37743b38dee828b37ac0a2810d1bb6014c3178631008e025c01a84a98e361c7409b8391ad4a377a0a2cdf70172375c140803d1bd612640a2919710de1e4c3dc80530c5e18c40238097006a04946b783912e52158c0a1876728f90e466b784991bde15ac2da4145809a361a05ccdf700a61a8434880b9028a377414389a51ade0e4443d803b02e613ac08789e91bde5ca42548deb1bb60434a798df70932011c31685b90b8e4d840458de905120144a44867093d31c3c38385ad0ed526960a281878e1e1c1c59e4145a8fe0dfc6ef40b980a6011c38d862f094e0454300845501720a4ca3f808b030e1cd205cc62d027637a424782fb1a4e00e425386010ac618c46ee80b905825c8412791851bb60dc46ec81051bbe0e246b7843102e605143dc8b8881733774143862d027637a424780510c5e129c22a84c905f6349c05c85771ade0e4421881731bb623ce0829156817318bc2538455099218042b182fb1a4e1c6c3838def0b020c0c6d481b9012202e43d1886d21591fa62bb8d6f0c5e115426486010ac6349c47987bd0f4a1fa405d80b9020a00446ed93fd2d4637724c5c29b231125b617d84a7099a1e7c6938ddb020a18bc22a84c90c02158c2bb87691ade3774218817301761e8c3dd814506e2527ca3e479f8c620b04b7496388cc7115429cc6a10d22047ca2940dd8c6218bc029809701b904ee288919481bb00d438d871d03e204da013c00b0276037429c800b0c3e009a2d8ce7f09f239e22c3cd3b09fe350229cc62d09e2) (ReplayFast.packedGroup 6 0x1c3c38d8691043a0864009938f2842144c2888b21161638ec71985ab0bb61644660401380a6010404b91cf002638b40fe82031b6a38ec2e68aac8027107ca7d8e2100265d446b840138e361c7409c822d026e0fb40cf8a788017002c3c18012817318c4a64935d24cd02360898bcc80fb01f4318935d2af6532203ed57b24cd009e3c9923f036255aa009c027002606fc013871b0e0e002c0d684a70c02160403e80130366348c69a953d1a6623a426684231a61009e00581ad094e01f43168027011a19dc00584a700261334698829b084634ca046c07d035a002c2538027099a27cc17d862d0cee4b141398039002619c40bc862f0016129c22a86010ac618b4046804f0f32123429f91950a11023670684231c1d009e317800b035a129c22a85490e0e1c3c251802705f61c6c383800b035a129c30085810ac601f4009862d011a350c69883550936033c09d879e811b5324009807d0ce20bec0bc862f001606b4253845509921c6c38386010b02158c023862d0c6200e4a5293610cc612ec3c99157247e0b0405a80af011a024405c91cf029204b4127973e817318c40398053049615da013c2fb00fa18b44ff845900ae11bc48c891512161e6c013858f0cca02e469d44598e361c1c00581ad094e18042c0870f2cce1daa05cc9ff00260bec0bc862f001606b4253845509921c6c38386010b02158c03e862d0072040ca5293610cc612ec3c99157247e0b0405a80af2e4202442bb830301710d56351869906720cc43168d431a3a34b41808a3f1482198452142fb835a002c25387ad0e361c1c00581ad094e18042c0862f08aa132403e8d3f0026040c22c923f05f600e474183550cc6386ca608b8888b302d405780911aca0c0c6e64355835a01f469f82fb0cc63a0c73a80510026040c01c862f0016129c22a84c90e361c1c300858106aa359418180691b9a38dc04882850b8d0d5608180390c5a18c405787a304da09cc146835527710bee317800b094e115426480130c5a465409d850d09e2359474081d7273106b603e801300161a84348862d0c5e13ac22a84ab05f606b47418d3f09a606fc5498a910cc22a520d6c01305f6002c317869100fa1a842758455093e12ac243808908b2158c43d870f0e0e06b43b5862d0c62533c1369266835b52ac318845f007206b496383891a69117e0bc810b0f310bee005862f0d2201f435084eb08aa127c255848708b2158c43d80131cf634f473f8e7302f200e4081805108be0bec99b445f850e0a0472394cf1c090bee2c78d9e80fb004c00582fb00fa042c08480dd1c6a087e04b80c51ca501f600582fb0e361c1c231937300fa1604300944300ea087c22f8e831b02009c2b593f12a36049411b8dd488bf087c38d870700fa160431685b108be52322d8cad90b622ac229cc539155d16c62eb8ac688bf117c3308539a46a2b4a22fd60915b90f860a28aaa843f002c38d870700fa160430080752886118c17d8013008e51e40a394eb0e361c1c2c093730e1e18b42d394ab043e050c2f28ce519d227043329130843f051c0de8d6a828f06f46be41438c5a32f465d8661197d01f60a3846300160bec00986990d4201f4181825f28ee158c02b846f29a2149426481431ad2009c2d889a28287015ca6093730286214443185b51cf6359473a84f90a6d050e350869900ae149402a804929824dcc3168143299201b446f88e311c214e4b9a4143a98218c49ae96a524ce01b401e8dfc80fb051c00582fb08c64dcc00987b1299e050ca6081550ac60f8403e80b988be375203ec00b05f64dcc00980b900fa21b42da8da11c0e013401e82810f2d01f63ee821f038e01f46cf955d09924f8a1f0c01329824dcc1f0445f8c5a37346d68d83007a0a0402693370b12163c9b08dc682871ec40098381028606cc6de41438f620e046de87b10702533c00582fb08c64dcc00980470d4618b431880b9076a09b4933845f29821f7c8e781490c02510c04194ab1192050c1ad82f9063a1f6410f81c70396365a3ecc7d90fba1fbc3cb803d000a380c9f28df88fbf014c024814288bf499c00582fb0026025ca6694c102874dcc00981431aa600f422f40b980160bec05c47b188c623a205cc013001618b46d380b9248616249b041478016118c023871b0c5e1c1c043808500e201fc30084550e6a16040a3925f11d10f86108800b008e521c0d98dcd1b5a0f846c144638c5e002c25584550026084431687b108c51efe24b8537246616ba231c013001612ac231885905360a64284ce45084638ca231c00b0956118c009862d0a1219dc108807305360a64a3b95668a131efc00981b30026002c25582fb0c5a142433b829b053252847234509802618bc00584ab08aa1324a9b8563091a01440bc862d0cee09cc14a85b510d221bc4369245232e4f8c284803d1aa51efe00584ab0f5b004c31692c523561eb23d8d1952c5e4d823d6ce3708463922284c1c90a111e7e68e8d3f1a4234ec181858f1a46071c0c346718212040c69845c7a982171a331d74d1cea126c73c45c7a32e1e4c3ef923f043e02d469081c71a4515de0d694ab1ad235946a98d1d1a8e358424d81790502040c3d845398dc6355c27c8e32897701440278e1688bf465c3ef807d043d0d560bc823d82ee39220d6c03d007234aa0a1c04b0026002c31681c90286)) (q (ReplayFast.packedGroup 6 0x15a40688cc10b1e37a217dc013005203e412b9150840b1c6c03481f900521c7409b801301f245446d4800b08821c1c2b1857d0962093c102825785ca377a102c0f900d2031c26491510256004c030806500c6002c2208dd7040a0b7c6ed80ff1a9e08b46f4842f088e20f4a578769051e09346ec822927bd093e67b821f8b9a18346f942058026377a0fcc01300d2057e6f58101021a353c6ed895d1bbd050e6d480bf0c5a18c459b8d07040a22b4a44413b808218c4317846081bb1c3c38d815f0b4d01a606e810501f6041c009800b08821a84348862d027607e40a1861b01a218346c38d4f1bb637a46f9820300d2164426a948909da31e20a1c1070026050a0fcc1430e1e1c6c30d860d1a9e08b42d541438c3a37aa09dc0dd020e004c387871b0276169c2d2860306aa185c6f5413b81ba041407d80130016110438d8707027607e41278257043e361c30a86230285095e005862d1bde359471b8615040601a4311937109aa31e2127c00b08821a8434884ec843f041407d801300c20194005862d0c3e353c6ed8de9040601a4217858f291211b463c8ce3108e111443485ae83f304ec06e810700161104350869109d2367c7398e7b0b1e39ec00584410e361c1c0a1c57d09aa15a4637413b81ba041407d810700ca002c220870f0d421c6c38e87150d2218b4317870701a255fc24292bd09d2367c6b18e351cf639fc28d8e7d0b1a04ec0fc8dc90606160c6bd856d028504ee350862d0c5e4f1c9db40dd8026002c220870f0d421c6c3488d271a42037469d813b1a82087c2748d3d0202043468e8d31049e01a40fb8d2d1a6e0e8430e8d3f0b4a16342678c0c843f186c10f424f9a42037469d813b0026349c032861d001611043508691045a13a46a08d210e1e1c6c316862f0e0e34fc2d2858d2afe350c0fc8d23060633442c1814283f31634005812b03be496c5938445161904ee0098d2701f2002c22086a10e361a4438394970c2a34fc276857d1a7a133c2b481011a3a07e4a5a8b0b0276348a10fc0d102bf1284a52413b81f207740ed8d371a3a08b428d8d3d01ea043418e8d3081bb3484387871b08ba03740af85eb0b5616442f58d1f024e002c217845d0026349c220821f038a04ec27b85871a7a347430d81f119a24e84691421f8026349c30e8591001610bc030806501f2110438d870719a234fc2c18b1f0b5e077c0f488691a4634744238c4f23d9057e06e800b085e34840098d2700c211046a0815f1a7a18446688d3f099e163c420415f9a82004c30a8d2681bb34840098d2701ba16442c7815f1a810376005842f1a42037469e81011a3a0c0c691812b043e350427b81df0275087e0098d2700c2002c475815f8c2234fa06ec0131a4e037468e80ff1a621f9c1018d431a3a117438786990d421c6c31685eb09fe16ac2958c9b193a198464f40dd8026349c22e870f0e360c0c69186151a8216ac00584410e361c1c30d85cd1a7e15f42b48cb880270194005810301fa004c06e94d51a3a080c0348d431a5a08b469d842f0c8634840af8d230256071c10f846d279652b210fc22d1a7616442c78d410c1a34fa0afc00b045a34ec217830322b2347c6a081d30b22193445740dd8026042c0af821f01b9057e00989ff01fa057c12b824f1ac2002c00982031ad218c49ae8d530c6a01940318d550c8623a433788970fca26e416092b284af03f40af824f1ac2002c00982031ad218c49ae8d530c6a010407c862d095a351c4ff8d550c8627749148d59073e30d209dc06100ca04ea127c0f901fa004c0af800b040635a4318935d1aa618d406884a106aa143402b8d670082084438786990e36351c2d281d3245235644ff8d55073e2c0410395b52739057e0af822d8a220d520afc01302be080c38d80132d4a1c1c005844100a651dc2c2871d0c624d741ca809700d203e41168e11049e360412b94a6849f002c3218d791c0615bc226422d8c5a08742d8415f80a6010404b91cf002601a4101863126ba016407c871d02be093c07982f911720bec1aa8125001618b46c18d8b1b1a36743cd8229085e4f94540822d0fe10d56316862f0fb50bee009815f0406369a127c15f0026080c1278da684af18c49ae9491146a396a127c15f1b0618c4009935d0406057c28985111b4601a4005862d1b161e6c31a85cd19e508b6005803f0c5a08a431a8785033633ca101c4af0999057e0af81c5038e074c9c785131ba1057e009809700a601048e780c5024a01a4030806501f2002c10180f309e2144c288815f1c3a385c2178591027704ec0b0415f8e361c7409b81250026018407c822d295a057c311839f09620a5c72585911c8908b600980650f92212c728800b085e11a4a8085910c463a1425684cc8407004c04b80530082473c38d871d026e0c741018125002601a4029806101f252b40af858901a208b41d0839f1cc23904a76829702fe48b4731422d824a384c70b839d29da383c70d82970961080e009831d05f2025c062805300d218c49ae80630f961fdc1018e110c624d74020806301f20e841cf8dff1c8208a414b91c902fe09740458e670942190c73042038fee38443aa8dfc835b1fd40af413b8f92212c23440138212042c71a800b002615a430c8e368027002c220871b0e0e004c2e2857c8027042412b8671021638d46c7800b0882) (q (ReplayFast.packedGroup 6 0x816102804700865434462912500b6087c4ba897f0d8e49cc4bb421f80b61cf402380432a1a231489283f90efa47044de85ef13950816462912500b625cc39e89b107f24702101c8c5224a557c4bd41f9832a41520afc333233e0cb20a1c04d241d04ee312924880b749f402d40f387ee44ea05fc6b70d62277a057c1e303b63ff2051cf5b03be3c9204bd03b268e3fd2049c6c105e1016eb0a89b680930f7c93c400d815e13e442d4009809e012c81490051e6e0034004805b1d7a025c0249185279a400481780a320160b0c4a2893f012618d481584dd204d028e089963e8093012c79b9029009240ac03ac11500e9012604b805b1d7a013c8029029230a4f34800902f012627844cf863500924e9c813409780b63af4006804f200a40a436093cd205e025c25080492056024c4cf4097801a1b040258f3720524e9c8138097275640aa04bd029009e401400693cd205e1b0402d8ebd012613444cf405b801200340258f37009e401481494370a2240ac02d86c105d240049e6902f0126028c4f0405b809651a479b40498942127c81584d1204d00260258f37009e401418d800d0d2e01248a780bf00120bb40878097119100260258f37009e401419390230636402c02d804b1e6e044400680bf0d8201240279005064e408c18d900b20521074809828d2e2e060c3b38009093e03862bf8c70817f013c8028049229e40040258f370636402c05f82c328d23af205fc0491282252c02780512c85028e31a90270143127c9d34049a052013c8028651205e012c79b832720460c6c80580490dc640ac30f805b88423ff2024c98107f227f2006c04b1e6e013c80290291b4a368c00681152056012419183270652038407290230d5654748178093259e27f4206892e8093012c79b800d022a40ac0878ebd0226402c040804f200a40a4134826f0f4e08c4328900105e240bc1618093128900360258f37009e40148148da51b46003402495210462016c134409381261b8c805405ba052013c802805b0ca240bc6d2804b1e6e0034024847b1b46548414f851120560a2c80586e312aa26fc4c0874313fa012c027840b0daa0c448d0878080b740a40279005001a36940258f370092368cb489520809303cc016802b0142028c8c3826b08fd00360258f37009e40148148da51b460c8c18d83270652464ca90900b20461aac078951d205e003481484390966012447289a700b602fc8918267130200d44fe8403131e03560cf836f2ab502fe025804f00a211d44f689fd0d9e215202dc8e508720124955847d0caa0994133808b26d6565c4c089fd030a100c104819f131d00360258f37009e4014814800d00b636946d186e320561284288854b0992186481680bf06460ca4355917f09ae16248138569108102fe288806901e6194c26080a10d55024e027900500963cdc18d828b2de901d625085110a9501a608a84a10a22544c23f40658eea0f8a00ec5710af21c8200dca8715061ccc5258a8527662314892955f14c1004e009801b1b0e01a400584410d421a4430f8d9f0202351c272955c8037007430f801a803b0074030c00b08822be200ec0690036007403080f90052016634886a10016110402c406182fa002c22086a10e3a1a44318870702760534032935d071e0b7c27295a2803b006c0be806901f2002c220871b0e0e018409d93e900ca0a5c2be800b08821a8434885c309ca00740634065a9c2355c0808e3480c31a44350800b088203e4034802900b31394063401b80d2004c0af8013028636a4095807500d203e438d871d00360094014813722a201646ed8257012612bc4c58343002601a403a81431b5204ac00d871b0e3a04dc07c802922a201646ed80ff1a9e095c6eb809313e63764114800b045a37a421782c1018e1324030806500c63774126834f27be1fdc3f1883d0f964d7c22393a306e2158c9ac8dee8127004c0058441295e002c00980690e361c7409b80591bb603fc6a7822d1bd210bc01480f9018e13248a88da900ca1104348862d0e0e112442187eb012617942ef8cc519e615f4a10860d09624e3ca1b8209017e0a24a4440bf8582004c03186a30d22375c177824306e22f22049c00b08821c6c3838539158a087c2be4059805203146ef401b802636a4034804101f2002c22086310276353c05f80ff0126376c9ae82031bae52bc4ff801b00ae03441aa84a10a1a03741039229049a2c0200dc00b002637a42178df700b2018c01f8dd9291208a400d8785109e1fc4a8080d504b9050e0348013001611043168631028637ac0fc82370276015402b8d4f01fe376c9ae8203295e52244ee41f9802601a40fc8d4f01fe0e446ed41f98016004c03481431bd604b46b7856f08821c1c38d8585024a03e49ce84c900ea0184387822d22b237a46f985ab277a16442ef8cb8828701a400981f880eb01a4009814300ea37ac0fcc101021a353c6ed813b060612a203ac06901f2050c27080130016110438d871d0e0e01d40968d6f0b0a15bc1ca8ccd1bbe0b94a578769072651f45f24075802618b411b813b00ea015402b89f11a9e522407f84cd1bb5050e03480130016110431881f9040a04ec6a780ff1bb64d7410194af040636a405f8b370286081c2868354840b07e40098da900d2002c220820505f60e541278763295d0e560058def01ba) (ReplayFast.packedGroup 6 0x1e56110822301151e1e45f91d123991e162fe815d23d21e122e0c40b0b811e162fe914a8f0700f401f86610c791c0638089ee8ed31adc940925d0eab00f401f87358e4a18fa380c9c90bbe245a164c039007a0b2201bc0370f651b5e01b974a8d3b00dc39a4671806e58d2332c0372b2d198e01b914c86d700dc1b5464f806e193a32ac03725d5194e01b93168ca300dc9b5464d806e4cd2321c037256d18de01b92b8887b00dc21e4635806e4962317c0371149186e01b91628c2b00dc8f34611806e476a2d4c0370b51183601b91748c0300dc8b24035806e00d2045c037011517863ba81a68b8f171c2f385dd06762eea2e3c5e70bba2dca2e0c2590b81170e38d882b001517068d791d129b916c6312872d06c222d22d5d6c92ddd161e0b7858f09f21efa2c2c4fb03d214dc897956486b30fbc1ac45798c0e4f1a26bc6cb09ad15de1b39318878b1cec1e245678ee21b5a266c6af09990cbe304832e85f71c5c17d454b8eea4be22a0c6b72de514e61fc88608a271a74b76450d897a1502284c6dd2d85118e0b4846286b704541ad41bb86ce06ea054c4c5015113fe39992fa89ef1ccc463438f8e660e3a004c04d00111376399913c89af1ad495144cd8d8a483225dc733228d12c63649682895b1cccb3244a98d6a50ca253c3f5100d128e1fc953a890b0154a7b44758e66504a237c3ed2cf111b61c4946088c7049c09f446185b6425222fc7472659116639d93d8888b155c222444d8aae16e43af44498d1e1a54292444783aa079c7fc444580ae16e4217c7470b4d10860ea81d11e6d107e28f85190d550e861f283e9079a0e4e3998392803b060400e93ba84bb013c3c3825c804f00e401343958072041c3ca43918b8215fa1adc51101e10d3e2ab874724c50cf607686dd08224b2a197c0370dba1d2423d865d2dee099c95b85aa8653284459083238bca2cca188c5f90bfe2c92181c74f0eb6032217dc1810ae24eea14fc6c91106215c29792de84af027c6a8424d8ab6069211bc6b505420cf4163422d806e1c6490f91fa806300b401881aa83771ccc1ef838e835f1b0415a80c105e105860b7816081530aec07580a8817f0ae4197407b887255fa01bc07b006e249c2ef89d680f700dc50140779d5e073c7444049a9324eca023cf69060242fa022c1d503ce3fba021c1bb035e3b0a020c6af07fa1b5490691c523c500de01b804900ee0104022807b008e0d6c0218ee6808f02fc4fc8345045900de01b8043817e27e4116804900ee01ec1ad8345049a010c93e89b48087011c0218fb5046e15a47db424d817e27e4116834507fa095c0dd8429049a20ba12bc0bf124108de02080470c3213bc4f289a1088a134c8714037817e248411b80bf13f2239c116804900ee010401b804700f60d6c1fe83451dea279431b86352b3e3bf445388b10eca1d8c892878f1dde3be48e0842904fe05cc249873b043a44c2126d6d7130908de05f89f9045a012403b8043008201ec1ad83451d3d08b605f804912b102fe93e8049017e25442f288f0817f08b405f86b1046e08144b7423784ae02fa116d27d045a0bec05f8237049a0a7c49d8257868a095a17dc7270e4a26ba14fc0bf049a0cf4150822d0d621b1c020804704ae0ff4970883f2c824794466852d0e6e25f49f695dc84af08b405f86b10d8e010402391eb11b2220cac886e8849b02fc116823724fa1b1c0248951129a24dc393873d07f2590211bc04900ee0104022807b0d820acc1ad82f0845b095c93e89950bca23fa102c405046d02fe11680bf040a010c02389b112ce277c35b829f049a1ceca8689bc853f01244a9840b12fd0936394804912a61b5496e423785524c9205fc237009201dc03d899d12860d6c02289df0e4a02fc024895322aa4a1c4c64237809208dc4a989df0e4a4a0c4c6836729460cec1fe824c846f01244a98967054244d419d880113bd087e12c970e840b175c2f2890c80f30d8409d405bad6e19ba024c20500b601e410f8049053e26144fc89e513221cf4aaf86250e560d9411b429f80f2087c024820500b61c9c05f829f131a54444bf429f80b608142b18243118a4494aaf88f6849b0ea493842438e4e5bba10fc24300f2081402d824d0e4e261410f899106ce27e4a51826f875209aa10fc05b043e2612126c24304de01e41b3824d00b626144c8821f843e598a137c05b048601e4a5183a9049a26144fc826b87f20d24915955e849b093402d897707f2500c4e5424d8bae0812121c20500b624ec1fc89490e4e500c4a14203a4561dfa03cc0790486016c101893912864ecc46291252abe24ea101c20304861adc102872b00b601040228047055e09ac12686c109de1ddc178852d119a0ce4441826f0d8e1ba2137c2050bae272a135c24304af1784102424d80b609344ce93b3118a4494aaf8970849f1b1c373424d840a175c4b1424392d2080c4fc8985040a1cac312805b0e7a0fe41b091c1046f2354ab889d080f308dc101823b04860814395862500b61dbc03c8043008a011c03d83b912fe1cf41d587011f62159c85842438582081403b8043008a011c03d834906ba42bc2b78fae846f25a41018967040a1cac97088c5224a016caaf8960840725944ef89e500b6080c9d942318d8e4752102d27d040908b62ed89ca840b26bc102927d250226d210fc6c713f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461cf80108303060412f4937809a24da4e4c1d31f0126164c281d3038e413a168c2e105a127060218f92937f06fc0d98ec690970a6442549bd83823b7a4dcc4231dfd26de0df8ea692eb25d4846499f933e3e7a4dac0c1018609824d9c09904990f5e8b983d707c50bd634886a305e926c684981bf1e1926be13080c69357424c0de8fc8934f41dc371908c901f1a5440749a58d1e5962173c2e7037a06fc75042e79db207047d142d385a60b9a4d1c6c109d526860de81bf1d59267e0e08ed4933b070477249958a722bec1f98b048c2b1b1c65842e98c2a149216ac2e905a910fe01a85a9087d263e01d803f00723a924bdd2c722fa25ea4b1c963131d26460e881cf1ee924de028893692c704244b1498f92c604340828ede91c73d747ff81e7213d170e38385c2812f238c04b498d83ba40e24b9c04d12e525de0eb8f2292eb25dc87444479e66111c80f44818a46130c2404919809a25d22b6c1091231025e04b856d1e76079c7ec497992f23e9a4a1c943123126167ee81cd2015260e0e381d103a6417a4c0d013039a3f7a4bfc3c70e4125f613e828320d1250e086894292f718c439049799f3e1b8c7d64977884643524bac051009e400a4b9c04f00963c9a4b7c04d12dd25c602a828b0115259e7b481d11e5512ae25580a12621251e4b3894692df012c792496d8f7a1e94ac1484b80a6212a4b4c0550115259e4b381c9038e3c624b3cf8503b63c72471c56d11c607540e88f2292cb1ccc1da876a92c7258c081810b1ded258e76a810720f5258630a91448ddb1bb47a680fb1da925764ae896312c125664ac8f5692c7041c0808e8a92c33b7c07d8f5692bb040c08580fd1d2925662239098821f014c087808a92334de429d8f6291ff246447f8f1892ab0a4414b83928ddb040c07e8e8e8dd71bb433c86ea92a70d241a28b4892a31b1cb4488552d611a4e34986a509d52536940872526f9252e1a28b4692931b6cb07492182e224824a3cf1b1f22073c7c1494585764b0c198494381fe3d5a4a0c48b222d24fe02b849f011524ee09581df297524e60e78fe6926f012c798492f81fe0414745402180425592493c1d7039e40ba490c17502d23fea48dc16b02f23e3248cc1cf03aa3e2a48bc1d11e7124360e781d5204923fe0e88f1e8eab134c3aa48f7915e4d4407748f398ba0fb461948f191e223cc1428277218123ce47890b704f64332478c279050e0a0c85e47858e761e12473c7490b4d23967a8903903b63fca471cfe32076073c7a1456d8ada07840e581dd1e4915b604b81c9038e3cba008c301002102be05180af038e073479b40a38ada02bc051456d9e763f640f4904489a349542b6800f002e1342059d33d01652386227803491bf0d9c463c8c714c20fe454348c787da231a464c88d0aea2b6a463c3f314e922ee39d8a68916b0dec8b843bf854a1af4b7c83be916316c446a48ad8c2245da116c71d045922962ef85db1521227e1528820912f1af4b804889825a4d32443c29105b20d72221c12b092e110a442c70b0e3e15f2440c69b0d4a1492052c09f014a0cca43dcb1d299511661b1872908b121b69c586e30f0d2186911842702d605e42ca40af839202ba42ecf3d206a073c7ee485b832a0f1242ccb4d1611215639e87390e76308a427c4970b69212e089808a908f134c8784845908a3aac0db8ece908b06e40e08f9c908712f436c85249083513c10782090222022a147c055051e022a41ec6e9238a4702415c5450a86022a405ca0d0bee17fc54f48078bde17cc54e463b8e5618ea400ca7d080629aa3fcc74724051fde5718b57031e287a3fac03f007a00e477543a38e7a0e8a3f9cfe9039e3d22192c325255e1aaa3f8c7292c890dce85990e706e63efa3f5c36904951fa65bb8b6d0bbe28a23f3c0f701ea00ac040826887870aa420283c28fc757dcaaf47df86c60efa3eec7210afa1104005475d8eba5bc21dcc07f07711f667e3837321691f2e36382a506920fcc3bd863f271a229cae947c9854a4e1a3e3c29505360e4a3d9c6cd0d8e2f12124c37f04911ec6255843708ad1eb6157968a8f070a5c14982ec8ed31acc44195d30d191d5608395828e6b0fe4893889889a355b42688844835b0d2419d8b9e802309dc3e387af01b2003c00881ac8e0308249c082068d8b10149a4464585220e3a189c313230d18fe15286c70692593cab944698dea5bba164d3610a49096e3b89656819b032c06680292655001e35a82c8800b18fc3c18005000d017e01e803f0d6e1cd202ec6cd24e5001e2ef891a800b1ac400288870eaa177c48840058e0200143b489e6800b4494aaf80050cc225e2002d1250d8a557c4429125000e001402f805d0e725acc93990091176191423487f904b51e7e01c803d0f3d1e6e1da91888f0718fc3b489c48e830a4c1dc463f8e021d0431f89b30e82280438089f70f362704301834f08ba278c3308783111219123cdca010e0227dc4e786cd24e6236444689e30f071abc3c1463f9402278c31f89f70d9a1ce401f879b0cc21abc02088871102255c892888511561b7415791e323a61b9c1f592188c7f278c395803d007e251c35d863f110222aca1e89f68f3f0d24162479b8e5615d23a0c7010e82278c33089f68e8326ac380803d007e27dc4f186af0c7a221c89289830e8228044e783f92ced) (ReplayFast.packedGroup 6 0x47326aed1b51156567a6adcd41085905660ac87989ab311046abc661129935561d596e28aab18a42aa88b69aa7052409b4d4f8db2567245ec2591179352e2ac92fc9a8f1b349454d45ac66436c9874d438932566a14fc6b3053d35060d985d29a7f0654adb4d3da27211ba68cc70f1a311a261b28689074534ee29686ea9a735cb433b8601095e148a69bc441129922ce35b872525b921d625c88748d8b0ae4b354405880a1b144594d33868a4a2a698c0ed0dba0d4498e47d98fb243aa1b4c3e307ca0da412283929a5734ac84842bd857a0db41194d1d8e3e347207fd1412be9004607f80109a5b070477d4cd1a072077c7f94c9d993a334484e4d2ba1d6108c86c4d2799c640ec0f58fd89a4305c44908fa89a3f44ac9cd876a9a3b19541ee4d1b807600e47504d198e0e1c7438d87dc8427022404282129a270a643b541e183c234240ee8f3683c3078468442138c1a084a64eccd1193934267bc905f03b6408a683d107205a07748314ceb82de05d40bd8f8699cf43b483e909b0846437a635cc6b2db901ae1ad802d00d50c0686c8f7306024312668ccd113063fa40ec8fe299c7077c0f28ff4937326e47784cd18396071c811408f8392071c7964021811e0082667c5a925fa00d2666cf792046073c84e4cc3a12206fc7854cbfa1fe15ac7e34cbd8ce61d1423992da99773b640dc9038997343dc2b4856b1f8132c60b78cb0996b10dca4a4cb182f63fc2651c03f007a41ba64fc17702d6404264ed04503ba3ff264dc6dd0665325e388857c992b1cec649c73d14d132463ab874b0e4131e608d939c98df21543bc45138e8a144a636d68516a9123e2479110960b2c149884c6b83a2075479a4c6182da3fea627c267066130fe34b8330986f1b1cb3085d2986b06fc8444c239446299c528951715651f2635886c70f912ffe35e87c8877f44dc3c583be968f0edc5a3479b8f36497a5f1d01b039e3dc25ecc2b100692f3639892fc97930914b6f4ae38e4a511a21fd5bb04024bb2182cf5b03ce3ff20d7c1af087d032ea3480cb275e027429342ff95c60bfc1828e8c95c72b8c7494bc59fbe3cfc0e79036976f06ac1034b9f80a6015c2914b7787f247ac8f18bb696db08341e5820696af0fe46034b4987de5a325a3c3b501152cf61d58734967349b46214b27a3d62ee2362d1390d890c5e954831689d72c9c275497f80ca25fc1f1432186424642593c4bf2be10c5618a831f0d552c864a687e892ef02bc7aa87f39fee076c81f40af815e3d140e78fe4815f07240e38f30814702bc05187f303a625da58fc4bd25512c265848df51b5607946f245ab8d8e16aa006c48b0019131ea0584c684e34c141384b1d8516475a057c18b015d2c663b89636929b1adc4a64b0b814e06aa3e5c6b30f950c462f9831094070ff48f7491b82d24fba099c133140505c60b8891a90f70a5443d42498526092217dc71105f51bee36595dc800705bc0014671805e19c2203c4070df5009e0818026801b041c006464f8eea193a584cb09039a07646e14b099cca072c6e949179502198462f40459ec2011479481d11e99238e471890d122d27f604d89fc8d371a6c352852a960b0a541194b018796290a57dc6a10d32149a57cc6090a452bd675881c11f092bb674581c11e392b8e1808eec92db041c4b649fd93fa4542520c819148217942ef8c928cdf1264337497d92fa419c13f9074900f2b8c4038a9f0bf22ae2571cac3159a17b45544ab1a38247141274aada20a44248704a93953a0d4c54993fa95575574b83946889ab135478984cf1e29135626984d5221527fe81a90470dc641020a0c17102810d4e1a981b3037e3b3a1a9d04503723b8a1a8c35306a2022a4efc9ff13be3e8a551d0d922021b8c87e4a9da98637ca549cdf50366374a544c9bd13921b8c4d84a7d81fa040c74849c1836636fa138c7a704e20da41c749bd93824232421c843059126de84a82e6925f24bc4db8ebf03823e424dbc1b9036e3a724bcc99f133a1b8c4bc81bd136d25e64cf899d0dc626f44bc4a798d8e21543f5d4070dd109463f5825093d306dc4f442c9897a4efc16484ee80ef06fc03b4329865217642ef8b2294870f941f182e50725290640c89a1992a1764655499d934226747d64927924e42aa51fc5e7146f1774618483b8d621acc54b46ed8d6220ecb77410982121bb2514d26926c526164c2907e943f3dbc0e790189437041c08681011d1d280e04c83cd034527fe4ef81b7207127f636082d70d55010e021927493f312f4869492f837a06cc0df8e9a8213042449749e983823b1a4a1c6c105e515b62b68942927327a44fc81c9127127e67a381c71e6527de7ae904703b63ffa4f9c52f154d275e4eb85e713ae27c62ee8b3293cf0c748c845198a325c124e8c9e713a23e9a4f7c3450f99217642e89ed93da07240e38f2893db3d340ed8fee93d33fe47ab81db2081279e0de81b31f35279633a808a93c70f641f249e183a2075479649df837a06cc7cb49c9a0ee06fc7784927924e272479c49dd8dc625d2008c16d00210a3e277802d08ad048e14783270245275e58885df161d27060df8f06934f5b840d58208933f267c0df81bd1d3d010e4e0804303623a7a272c6910d4213923f5c7eb230523864d39092887f1844470843e8fd71fac1c649d1836e41024e5c36b2305)) (q (ReplayFast.packedGroup 6 0x7cc136850884b7340467e835126d21b8c17e41af80ba03fc39885c50dba03b430381af0a86354412d8025176d096e02e85c50e6203fc1e095a5035e096c26186a10d4a1a5439886dd27aa10f4b2e812d292a160a1e0c0ed0c0e15e4018820686a332146808cfd0d6625443308cf6835f03b430391f915f6148c1a893610e22160c103812d161503fe398805d0dba56943168cbd0e8a583c07f82650f2a0d440d783c10acd06be36e960f0c5a03b430381af12c21a6c064825a87831d14b07882b08ee49042e29495032a15fc0a5924d078a177463e43518dba03b430391f91f661a94af4825a84cb099433a959c84b703b4303820681ff1b743a2960f197a569407686071a0a30c41f98c851a025bc43e588d516e644dc1e0818b040e08843ca835104ca59c202ec25b0a7e181c2e287310c42165c2ba8bcf178e2ec45dd80ff00b9165e11082230c0e1b643a295b5238610540f8847308ee210433a82130ed515d626085751a2a57fc6878d17104e220c266457585524a6c2cb44c19a0a33dc680804119f9096e15582a907de096c31395ff104e15d42608cf10d8e33b2313cd0518624a6c8d4425b8db21d1412d44c18982165e94e93dc85572eec2ee8ba084b70aa41f782ab2bfe209c2ba8cf119da31f436a868304b515d60ca88290acd0aae6828d0119be1cec8e082ab068a1bec46c45678bba323a260cd171a2a323c313825b8d66096a1acc2a907de27ba0c9c35909820d640ac81c50326141ead285e70a0d155629696c08a0f177c64341938326128e2ef8bbc8327177c4ea819286b305641ac8789094656942ef84b18bce320a251c63d0e76128c37a93890bbe2ee2251d6450bbe30ba1acc35902b10c1e1fe830688cb5694638435986b21554232873b0d8e47049398b5686b30d6425888c50946177c61044b18d620814a0f85df0bce569463a43598e760d642ef95a507e6480439285e719010d663588205283e231489286c70e760fcc8df42ad81da181c69882af0a86506c29182532c15064e2ef8d0306b233e20c8c3c1172d05660ac864102b206440c98ca119da33a49138c53242a337c25c819511b2235444691dd0bb2174c660854d0de61cc42e2857d088215d4672419382b206442aa81930bbe0fcc3d58cd88327177c66d4159832207140ac81931a2a32dc5008c691a2e341423386cf0e7e189c2a985ed097234fc43c887710ae225443285070a0212c445f85930b2e1b84298866925e6159c58c87af055a03620c9c1590322116426081930bbe33fc2ef8c3319f21c9498392171121185687d90f90b1a405a0acc1590c2a32cc3698c651a02598469f46158322056430a8c4b1502245c3c346158c2a489c39d877911b2235444a91dd2bea33f4655930719ed05660c8815915021e243668d6b11b2225433385df260e3152333c5df189105660c8800502b2177c61785138a8233d20acc73b0c2a1ac42ef85130bf2511c37986f50e4e1c948e688d710ca205446c88570bf21cec6158403074e46a43458cf308ce1e1c2c98597096219a433381588a27177c65383f30f5632920c8c1910a26190667085df19e1144e2898cdf244e32843698c53184e100c39e8d3d0f0118f62ef8cdc8a27144c2aac5df18a1144e2ef8c212c8a10163928cd8832306442028cb718d2341469f887d243a5802202c4050983177c62e4405880a11662ef8d02880b177c20285e5199510162ef8404884f179c64344058b8a1cc44ec89d50e8a071467c872523662ef4619867d0a9a15f422092d9129a197c96d41938bbe32b20c8c4590322064c1b1cc4d0bb2316a0d7c6db04ce19720c9c1910ede489c1f989a10da6537446a91dd1a7e216c61841918e8a1cc42e292270322264c6258c6518b61b4c2a984b924e6236446a88dd0bba220c8ee878f188e350462f942f0d5e2e6c9208c09084e10a45eb83a906921dac5ac865f0cea0d8cb4486a50e2e14b434e80c3134506469138191196634043c68d3e8323489c2e287310e8a1cec363877911b2235446e888d0ffe477489b878f2bea0fcca968cab13a61bf45b981910556064c12e8c8517761b6c67b83630e2e1d7c2be81490296110496c845106a21e7432e865f04ce18f411a81ae86c71b6c39887450c5a4c6c26084bf0a260dac13385a90fb90aae3578cf684bb0fcc441880905520d14b1d968709ea1f320c9c4b5053e5a1c6af4191a44e1cec363877911aa4774afa89cf07e644dc46b88150ede19042028bf505f20d8c91e87df1862064c0c882ab251649ac1a5825d19ee1cb42aa445988b21e243638d6b08cb23543c584649ad749cc8e68c488f13177c62c4465a502177c62a445988b21cec1f985df08ca179466344658d621b1c96e87270e4a331222cc45907e61d142e285630e661cec2ef8d6b0da617e48e6882311b2235c46a88dd03260644441881510ca1e2c3c7928119ea1ac42d58d6d10421bcc37a81b305560e9c430873508520eb41d4834d0ed6271432f96890a621e643c484650b2535b69408c2a9ad732a435886c72db235a63928ca49acf06dc7e3445988b2177cb2287291acb1c945f744598bbe11645e94d3f8bda34fa202d22717ea10145dd4d638d6247041028d6191aa1e2ca0f4d5f8db62eea42dd37f0e860d94201885b0f02332467b872b25992f5e634876f0e8631a462f8bd71162) (q (ReplayFast.packedGroup 6 0x47742e9868b19660d24af144c58aa659b45d2927307fa0a8419d88d911aa23743ff91dd0f1e10a46a0867f2e15056691392ed087e56ec1f5841103e607f40c5966d0efe23548ee81590972174c2ee855318fa309c0fd8bb082b3489cb3695bb031632845d28c1702b207eeadd83df0566330c0fd80c3067255543d383008987177c09dc04900ba04ec6828367098632ac66f8b73098a00dc06a84112ab606848e688d911061b4c4e98d010d6a0d24127865f19ee50f467e86db0e8a1e7427b9425087600d2262d1cd11ba1e3c46c8b7317760ff419d842917761ffc5b98d01037e318a261d2ed087e0f7cadd841103e6067cb368cab13a633dc36b8c31177647ac46c888319be170467e83670eea1d1468084f7068a1abc12786e90cbe14b423996df098315843d3843b0cb511ce2e2862083f74bb41f583df040640741d4839f03761e9c862413b80ba012409d847316ea1af4b0a8ccb13b632b41b387330b8a340c3648487119a220c0fd943f177a321c06a84112ab6068467c8ccf287a33fc258c7452849121e9408cf883f70a841a48cad0d921af43ff88832c66318c37486e7190e02ac296865f09de4efc96c81fb19f21e742538cfe88e74bb421f95bb082207cc5de8cf90d6e4a0446688832c2a332c2e28d0308cb58ec2968620878b1cf4610413b8276017402483c508ca337461083f9080a500a232d1cd11aa1e2c94085e5198a0d9c39d91cd11aa1e2c2f292810b8a11943f486bd25c21bccaad87e90822473446e878f11ae219446c88830bf21cec36981a1138e271467a834918561ba41fc826b0a6614c4430842907520eb43cc8211037e339ca2f8f0e88cb1fa4b86941e878b32a460a83f91ad2500a09dc04900ba4bb421f83df2b760fac20881f302761b4c1e28c2119b21cf445943c5a39a17e446c88d50bca002484888830f16087410d9281176a30ac4e28cc50da6171467a90ff0d620d14b1d853104060eb43cc413b99322e8c65286d50d6e1c941e040e38d821ccc3108ccf0a8e549c4b892e680930174024813b078a11946788c05196e2e042a985ed188a1d0c1d583611a2e12e43b8834901c511961f4922708ca2d445f58be10aa6473423984b911aa23741fc91dd0f1e350421483491801119691383e908ca12c461384738972154c8e688d911aa23743ff91dd0f1e174c0c5961f16aa2e5c1fe8825187111965b08c172a2e32ca09dc05d078a01242328cf1196e154c602973d0ee2171468b8c450e860d84239813b10ed11ce25c85ed0aa6281c2e985dd0316323c2438473179d121e1b083ab0e8612e42f685530ee20d14071c0e3027704ec68744658092489c2328beb12d62f842a991cd0972235446e85dd23ba1e3c5ee85d31a821b040c58bd507f210a4600942f10da2e145fe955b0db608b2232c049244e11942438c27096312e41d5836111322cf446b88d5101a47746a086f3037a0dda243c4b90aa647342ee88d50bb247746a085d303162cf460e8c1113123104a1785c5172e11ceaad861b01ce11aa232c04919421cec2a987711966597c46a8c170b6232ba1e2c05d0bbe012602483c517ea34145b98d012a2e30c21e2c3c517ee2dd489a88cb101a1ca467c823b090d0f1623286d3078a2d3c5f386bd0e7617e46b29446878b0f14233c72925c24ecc5b8446597be2d7c60a9517195101260248d051956489c23283f9186111963698d0108ca2eec2088cdf17ea0acc61891cd11ae205446c88570e761b4c945926b0672094c9fa832d19fa033c3c384670dc61412232cbf5068a4a2c61844278db61e72024c42708ca12c45fb8ce12c2a332c4ed801f1a061b2435893b3119a22544418049177a0354208847319fe4c1c67c44738e8a1b6ca1288ac8093171439880490cbe33e49838cff0e8a1dac1d48473165912c61e2928119ea4ecc5f74465995a2f7c64c873b0e5232a490083f91829109e2328426890f0dd4619447387ea30ca232c01907860f164629125239a3374aaf8c20878712c49d985e717b50f0639d92dc83271b6c19941598aa649cc2f788750031038e41988771ab501760c9805d02b2038cad28c470bba316a071c19300ba31a45cd805d02b2064c62980e31502317c0208c6481c7316c2f785530daa1cec303862d0db20ff49f388d911ae202443285dd188e12f429f850d2b6a470c067845d11a2164c5ac85ad0d82268c31081f71cca27f487a405d8326056402e80e2856f0adc62743518dba1d14b07835080bb017423243518dba32f4132879484b7304462086bf16a9038e0ac819301c506462608bba81c7038c02e973d0322100494d929d237e065446a8bbb234630c20c8c4012e7a4a6c94e91bf22720f0c0c840e381c601740d7c53f18e1038e13086d90e8a583c02e860701c6088c12d87950cea55043ce828d1a3e06ba130c6d908e619cc3ce425b8c3a038a0d7cc71097a56d4074826081c7181c31086d90e8a583c02e8607082a083407480e30c6a19d43ce84770a2e55dc1308c7081ff1cec613407b8e8a19d4131954080bb06bc30f81af0446084402e80ff0dba5694076860723f22bec7d985230d4a1aa4262848108ba01ec9b095a901120d4410783c107d6096c68243c18e62171464b8195090e022439885c50ed627ac2bf9717070653fcb558f411fc2415c82d8ec7143617742c24351a7aa) (ReplayFast.packedGroup 6 0x46fc0c8d30b11b1032e02e8049006e04ec03d860702b24afc1ab8c451a2e2f3c5c082a1019634542538d0e8197017402480370276345c5c086b505421b2c1fa8a07140a280400f87330c0e13c436c82610e8a13dc0fd8e2f21c238ac8678d050196064429f95b50a1a43740679469168e1f3477990c9100a02b41d783ad0ffa2284acd82370ba2125c11a904d21be0bec1d041fb8e8a1b6468b801f0c0e1dd406580438a7e56d48e1946903ee07f423b84730086463c2b040cb9a0a4a845c08c8f019602c46978191816212dc26b407b8c0e4bb4add807b082207cc0fe8191041a1ecc42a92ed07d646fc46c888303f62f2c5e38bc10d5e19842ec9689175214b423941fb8f66215497683eb237e236444a82ad0bb217bc1ef827104b214fc23981fb18390ab66138ced19d24a1467242598bde17748628c1104b2322a106cc451a2e343c68a8bcf2b261abc6ae9284827700dc09d805d0092181c10682ad02b3104407691bb02b20cf2156c0490bbe038c1848bad283e46dc156430981c61b54185830910aa46fcb8688d916a62dbc40488951106087a184c30b0db21d14184430b99ba2dc439d970c8613038c35883090eee4a04377970d0fd10c2646688c526164494b628b64855b1cec8e08516841b01ec42a85df25da104403d87b307d646fc46c88d510122254441878b250233d45da8c2b043e33ca03dd2ed082218b403d413b806e0124303805d0276104407691bb067a4bb40acc28b2d56083209dc13b094611642ef8cff19f24a048e384cc8277007c02e807b0276177cb12413b88b21b642ef8745177a2dd4985815880f71b643a2960f0c0e4bb4add91df033e06840fe807b0cba549c09d407b87be0acc36c87452c1e0d9c3d396eb037653fc03d83b710563eca10fc34504b20c241858649019e1a0422e85550dd100de01b804900ba0ab41a88ced180231041d891bb043e0ce46a38d108763310439d876f179647ac46b8d011a16154c03c435180ba012401b82ad0d8e0d445f58c2725160ce41a291bb17610d4602e8049006e0ab420583510762569424043b197fa2e140208bf886a301740248037055a1b1c1a891bb2b4a0ce49458a3718210d4602e8049006e0ab420580050e7613c41a88b97130e570461e83fd20120bf446e878f084a0ec4618873b201223548ee88d91106086c10e85530bde35042ee867f14f2350cacf4351855a0f0c39d855306a1102e31686d90e8a087c2058bd5170a557c1fc88d926162d448ef848197ba17745fa440b843e1d1436c862d0e76102cb2f855311b217741a88b9718220ff48ef930b16a9102e10f8c3107871b1c2438bba86a31dbc1a88bc11162557a1a8c6c71a650ab66228cf1180a345c3a192a11a0a154c1568d1506a22f3cad2856686a30eac1a283f504b21094408926a855b31141d5821f179e0d141fa8425106601e4687421f8c0e0d4209dc4770069038e1fe83f9171d00de071804900ba04ec8dd8339006e11642ef8bf319f6351c617403780ba04ec15c841100921b748dd84850eea038c19e828b225a493c01b83e905a20ce428385df10aa1b1c35895a501da181c1e188cd112a220c374852d0902021c1568bf1251630b209dc0e3027611642ef8855043e145c8048bae843f235c40a8bb917e633ec10f8c2e8277038c0028049027615d442a840b171a2f441fe84c58e52480209dc0e3000a012409d873b0bbe102c26283fd171d1316900872917a5102e205941f118a4494aaf440b8d6213c48f5840b11b2235c46e9403110620543c786f5074e179c1a2963b2b3e109421484c389320eb41d78467843a566a09dc5df1866130c5de40e3898a012402e860706a21b64316813b19de2ebc5f48c2508161b54394873d2c82038c8ef8b6682771b6431684590bbe145c46a813b0f16477c2338bf28a2f1cec593900917291316024860700ba13141a8c41101da0d4410644c580ba012426285750a2e177c5b28be72a2e308228bc6d90c5a477c2ef85168aeb2fb45d98d551851145e6708c2107f2500c5c1813b23d5131602e80490a2e0fa42ef83570db21d14b07860712a6131400095b5238603a423b803527d607f4a2e45178bbe145a299c74300f1145e36c862d23be1312282d6151755131609d84c5171e557c5de44c5ad8a30cc261cd5517ed12c61fa86d1261d121e6828d331a0105664668486827723543c583c281c7179c63d404980ba01241b3813b098605646788cb70aa617b425c80e3170213145e780d50822556c0c581a10ba621e444185dd191e5cf450387331a2e171436486b523aa333c2589592898b32dc25c87710a0a131443c45058aa632dc2f6833b09721dc46a08c4507ea10a441a84c5ada2343a071ccb7097217b42a9973d25da10fc1ef95bb03e607f40c5819f034231142e9887710ca1d0c2f68553140e42447b98cc30bba06f46478fc70186052c07185ad0c32164c27c90fc82b30d9c9138159098a12e42828b690a2e2ec401b955b031614cc46c88d5110647742e9854d09ee33943a28ced287a33a2299d2271132309a28bc6d309721dc41fe877f11b25b44672450589720d9c2a991cd11aa23748ee878f0ba635040c5955b0a0a14245cb83f9257e10a2284c3fd241114165a5942f16f91316913836719422d842a984c52ab6062c43987fb105e305c1fc889911aa)))) (q (q (ReplayFast.packedGroup 6 0x51427685c5030201f418744ed89da187c38a8d19028a01f434d44ed80fa002c22086a10e2a1a4424ac4e90d7d051e0bd81791bb9051603e800b08821a8434884ed0e364984638407d80fa03462e2800b0882186424a407d8e2a051403e94771a321a0a03ec1450132002c22086a100fa045c30f89ae80fb051438d86b300261c3c2d2800b007e18b4034862118f2034402185472956188c94681472c4209cc331867700fa06220a3c1471bdd051600584410e2a051430f8650828b007c38d86b30e1e1c5454e8d190c42169406880432daa188c0a246d1809e01346c6424985ca092234dc30f2b7a1a6c12f449d8016110424e46cf8e2a1afe68c8c708d67002c22087150c1e184c328cd1909290c3e328830e8d3751cc4744683804a01c40a746819382378233fc9b91db119d60d3939f231919a661a8f028ccf346412f4651836606fc691464fa6a2246a1cec1770ca10e6e2d485808363193c1ce839b1d663f6c0d88fec8c9f193c1cf8eed20e606c48244653a58e0bb2328c16d02f63fea0e5c1cb03ba074481b41cb9fe2072c7ef464f9fea3adc0d88fe283932f140e48f4f03b63fc20e4c1c9038e3caa31ac4df1d4607540f38af489bf137c57646278c4e18d44c68ff28c933d640ed8ffa8c833dec486909e8c7b3f840e78f408c6b07440e58fe08c4f422480a81c720a903de07b969b01e9186e7b6901503b641522fcc9e91d4206e47cb45ed8932125c4a044b18962327c6309084818f00ac0179699018d170e2e18ecd037e410a2e1c1b303723b82138c5c304e1174623d88e68b8318dc1ee4597833e0ec4a864593ae920f522c8cfbf036e41522c5c2b325d1136626c81f3034251741ea8713061113662d1805709b1161624b8186855f51ac1574583836e3cea26dc7090e2e1c4438d85572c051366a0884d8886b136c21a45179f76070477f450789024bfa26fc1bf037a3a1a26cc5a509021c7c32944a58e8e0b662ab85a682e705ec0b98fc482e3168c2d2874908fd01a60b88506806f00dc03482d9297a128e30287f88613168c02b865085b301a401b844d18e2187430f860505b20c2427795a1155656d216cc037089a31c411182210c3a187c30282d9006e181430e8747288616842ae87b1281227ac22b4309a886168a16cc7472b42168c18485a500ae116416c84a289031c0c38485a4861713bc30889b4855f0abc26182f08007013400142d9894a5022034c2d90a2e00dc3028619090215844ef830b01ba082410385a30e1a1d24a34955d255a01a4195931a890300dc3028481090b1d1c185448185b224bc28b80370c0a0f8c2268c710a7e1204a738208890318141034391872230642ef8c1c872317942ec8c3085b300dc302858305b2145c30c803705ce0e44af9802509010e4601b86050a2e186416c82e718f214fc41680990722137c26c811b2b2a067c1599177090a10441e885a30dbe19942438cb90ea216141a28ba90bbe2e9a2c2ccd30bbe331a242c51705b2186401b86050909160e3fc94b885b32dec16c83e2890300c43028c79090214fc2a3858285b3145c30c80370c0a0fa416c965b2c590b6601b874703420f341e786052afa0c24328962d27ee0b64aec45838e9258f22bccb970bbe2e3a2bac2df146a344cb4f4561937e32ea2aad03b036e3e9228bc0370a1b1814284c5bd0c41141e4908d2102de3e1226bc6e30a79133626690a909264282266c4970922428a261d31d233a0cb2185d203061512c60bc8cb0894f125c3cc448181321202252c9eb0c19128e22c959c890f4f4c58e8232890b06843a3957d28ba1942142c2852c6112069ea865086131d1c94c89eb0611004600890e688ef01340258f2c88e70fe439e924b18ad116633989e488173e247f081b51d6900467b690150022430a1e1d48f02aa4d64a429602860f0fcc18343b98562190a1d8c5b90aae1d1c2d381a10c9d0d4624b9336861705540a9935928010c262d192990b4a1294a0442fda1fe163c80e42ad81020ee2155c17d2a9909c6ad8857e84b73b840e08fa884b30ce4375421f8b16164480d421b8aa630da106cfbd03823c020fdcd2d1f7106460c881bf03663b0a0c8d03503723b5209dc13b037e06cc762413b827640da0acc159037a06cc7ca4159a06e06dc7d0413b83723b5a065c1ad16b502b649783cb1d4501eeb0a8cca80930ff4a1a91a11125010e02e8049006e04ec303807b02b20d5c95f80cb008600140c881fb07fa02b20c8c05d0092181c01b813b00f6056406580430f66215400292bf09e20fac0568bb1172e2eec5e5895b178e2d2c2f786b5040629e42ee82fd09862ac2056c7b310aa064410684c9015a31046768b7d1a2217bc45e40ad89e246fc46c88dd0ffe202444a88830f1e586410f86b51182318c11885090dd20a1c056821b1a85087e5aa821f16f108361068c4116fa34446a28c8c841b215410691bf11b21ffc404963304b6226c6454191986233f45b98b77234212c2021c07b0c0e056495f83570db21d14021819103f72ec45cb8bbb0bde0fe4870419187fa43840fd85ef184e33b45b481912abd010e316874509ee01ec3038159257e0d5c399877500860aac1f586d904b207ea021c7450db218b4303804284b309642ee8c8c84b31b54106930b11b247ac9398c26841b17745ae41fb8daa337c6808b730e76) (ReplayFast.packedGroup 6 0x103439e88cb118a233c40a91250f1e0e9499381d3227d21ce1d587292516109433c9445106118064398b0d181a180446a878b250231da439c0431519208e0f995ba88d344dc3c5846916911d763a387310aae1a8a382c24510b11a665238a33148a50b4b228a308d270cb4183d3c9060d17ee3949345226908ee2fd823b1681100639d92730bde154c8cd43c195922b7c50a86ff150503a607486030ff103a61e080e90d262eec5e58bb1179e2bcc3638a33042a10021e0c0e90d2628cca0a86b70bbe0f02349c0e9008628ca1e0cbb517722ef45d68aef0e4a1b1c1ff83c0889f4b841a491f0880f1c1438b858088032e5c0c7875887db358463741f98e7617bca2340e981d20fb41dd81f9168a2e5c5ca8b912e0e28c4220805d129a198434c41f983f2101c5e58bcf080229140ca875c880f07e42038bc3177e591439e84031ac650b2203c7252c8a208a0fccbbb176a1c945c79645177903a60748bbb176a1c945de9647171d03a61f683bb01d2017420340e981d20b041dd85b72c5e147420a830707ca07e420340e987da181c1dd853f0d2657342778fb3089e03a4203853f0c0e2e7c01b805d06d6117a203d42d148a291cb238a3087db0fb45e78bbb0dfe2bca1f6c3ed080e208e2ef8a46880f0fb441183f3080d208e0ca81971411101e1f688230bee54d457843ed977a2bbc5da87250d6e2ee4363840714790c1e18383ec8c5b0ad45ec45a18aae18142db93c10b410f865a68a8707c2317211dc23b0c5917ee11d8b290bfa17bc598423b8bee17f466e40cd993a08ec06644d781920692188c5fb09ae17ec18885ef0bee2c521f6cb9907da2e7242dc3f316ad0e8e1d6827b074521663a3864309ed06b64a9960c819706b44a580ca908317c491d81ee906b17dcb5446158a96106a17ec08105225b1a10fc615043e0bf226bc31109ad20ce8d8832b064920b6b898ac690532a1c33e8a74904b04548f648118bee1fee2f98b1a8557063c0ca8b068017002c15547df8016469a3eec00b19211ece0058bc88f63002ca2a47af801625fa18ac00b06291eae00595a885a3002c1684519801614623c6c00b2b9d0b5600582d485a7002c1694789801622b23c3c00b12890c9600583248607002c1814781801656c23b8c00b279d107e005841e8a97002c2a542cf80160b3a17dc00b05f50076005801c88bf002c22f47438016477a39fc00b1c451c8600593f88e3b002c9d6438780160e1a27bc00b09ed026e005809a8e37002ca91471580165582387c00b2a99032600580c8870b002c1c240df8016037a383c00b2a951bee005932c8dc3002c9fd46df80164ffa36bc00b269d1b56005931a8da3002c89446cf8016463a35fc00b11a51af600591768d67002c8b646ab80161aaa351c00b0e411a86208833d23764bb4b95469b8d625a22215c3a908551a6698a95a51725170639983670b811a46005877525da4fe420d466787fa508a328c3f914e516d624b85b524a603ba18bc355062e2862318cafd0bde2bfa274c60500850bde17b84e88c5b340c2f88cee8c470f448444601881a512a2c3c18f2bae316a0eac1d5201d0c5e18b8a0f0bde2842276c27d206113a667885f11a09139659585ef1665135e64c85fd162d13466e181c71bc912760a58188866345bc198449582ba3ff221acc15147230b21f0c18f10b10ec6005877509ee469a1c7ca6b0bde29a21aac317158617c456643178bee17f455c430fa322002c089831685ef17dcb4042f587e6298215bd1c1289622ea132d1c12df6324a0e6ccd1039a074c7f040cd993a033469389831fc508f63e3860084770764693421b8e4e4802109d1bf23c61cf453741e1ac2a2ada0a3c19f0761051624c84d6827f17bc10d40498daa0122091c29b042503760c581e081a30fd498740cd839a338a010c0fb004102f62ac8bcc80271b2c009409d813a10d205cc6db056d01f636d826480c30c6409140598202161a01fc9b713bd007e35e889e80270fbc8d2400b81a2002c30f849c80170344005807d0c261c5468c86cf0a7e03741aa862307c1002e00988e928e6002c00f87150ccd007e005801311d2018438e9183293e007c17a89f529c5007e474972f01320162005c01300c2007c01f8147001500fe38e838f0c62051200fc01311d2018403e949f003e004c47486b30d35002e6ef8dbd1b26071c00584411bbe5d0469a82f71b79004e00584410d421c5434880130929007e17a800b08821a8434884e92e8237f45488a4d04762882009c013299e05fc030800b08821a8c38a86911a32139411e80cd017a53fa009c01300c2194403e800b1cae394c69a84d11ae5004e387871b0e2a18b431887070eca1a6c35f829312f6092c9ae94630ca21b44005803f00260c3c05c87930f720dc4030807d08821a6438e84e509da557400f81c52ce250ea00fc01f0d325574a3a9671024a0c1c20a813f1ae91afe34d80610132002c22086a10d7e04644d746bf8e3a456c35182ad2aa91a6e030800b1bbe395c6b994c51b79018600584410d421a4403084e90d9d13b603e800b007e166c8cb8def10de13b2030c0610d3623a4359d4732e5e08f600584410d421c5468c95ef135d051e0a3823d1bdd1a6e38a8d192ea119460058491092639ea276c56924a10c3ea7594f083030a541c74145a6ba538a03ec4ed0c3a)) (q (ReplayFast.packedGroup 6 0x70407742b7921a2b0a0cfc8072b4a0c5a00ec90d25da0fac00e88d9056d0076441888d121a2aec35786c7003a2b04392819f0d361b9ca998639067208d426791550861067e55d95bb0eea1ccc3308abd0db61d14a9480c904c6243a00ec90d15761abcadd83df05664bb41b387750d32106cacf80412c76164c0f9819f0342197c55e852d0e8a13dc2608053048a49dc00e8620898313dc2608474921f10c42ed8ab8921b2b0453d8a690a822aea485d55f14d1241618c959c9207546496348fdac2a335c2ef8ab6802b00543c948fb8ab60dbc35148f58e8a13da477d5c72b150bf615995a72a320bf496348ed863e106a474c2b901aa104436d942500aa1aaa469d545184522fe25e854a913b00dc5644881815a137c0f68faa85af0b5c9eb487f8b8a4d6242cca930145210620c93308aab482c2aa42b18562570a415c34d11391fae639879b0bbe2a2a0d1c6c703451e6e3cd8cca8f9b0ea4259479b9832331caaf88d50f1633142398cc880db21fc0364795892e126c88946d18d3e1a5c08a86d08f13285450b8789118a449450c955f14151e269408a128dab0accadd927711125162131c0550da9008e01182628773008c1dc462d804618b2382c02310b11bf601187048b83008c2e042e980460ba21cdc0230735116601184588617008c18546f180461e5234ec0231a391a0e0118cce8cc7008c3cd465580462d1a326c0231395190e01187888c6f008c415422d804608b2197c023065d18be011898a8c23008c34e45a98046198a1b5c02306d515de0119524888b008c2bb443d804619521f6c0232409022e011864c80e7008c3214071804618da037c0230879015e011862e80ab008c3084053804616a201ac02300690096045802380a6008c03980430049014e0298605117d014e0118025926a1fac011c0710c1e01cc0118a070bbe276a011c68300e2184c222858900de17ac0e2807300ae009401180530d8e1cec3bc88db0faa0694305809709e222041f580550de2505c1f689d3031e21021f6c6c700e217ac03985df0bce24f44cd942f0e420fb2378c21500e51a0e03989fb0bbe2732222c6fd0f9a01c4301806f0de201cc0298613127211143418a41128e13e410a8582918324bc17383cb0c691f3603989bb0bbe270a2a7cebd03b63a5a038c7cd00df01c4037854e8f9b071402987cc9073079c7f447ef803a460a0e9c1d31ea51fae03985df1259196e36387ea8b4340b40ed8f7e82c74774a26414382da050a081c7c30fde4f140b1405580ae015408187450cba196c36c865f135226b44a783fd10724714b5d41a38ef6229c11841038e8a2522039c92500e201bc012802300a601cc494891d020623b42d0822507fe5aec46a878b276623d4460809703464bb4477835d06920112460c103082e040c946891d0b4224a408188ed07fe5aec46a878b276623d40378071044a014c03995bb11de0d741a4885c8b43040c47689290bee243a081c92900ae243c08185eb0bde435c4854103923a24a42d0869907fa0d14081818b121e1b1c358805700a6175cb5d890511b22354222888323ba242c374944d0a5a12e4b6089028b43040c0c588c111fa243c48e892900e201bc02b8055004a014c039833d0822240c19684b906ba175c09f92ed120a242c0a685a09183230447d410391f624a448e80532abe0fe446a88dd0f161e3c9d988f5118223f4b0e81030c7e081c1088428918324a42a0891482072474494955f11aa1e2c9d988f511ba1e3c46c888310121ffc1fc81c50d8e1ac402b95bb2c3a23bc31f869911a24c048ea8c630dd2280c1d683af0cbe040c30785ec917f015c86b47cda51a028a37ec1c525191bc602b805312ed1a363698bfe8beb17fc2fa8d04838f56fc4c081d3038e414a19dc33b145518fe1a286988967197c43b42a9868a0aa21f7c4bd117d0aa635887730d960aa41f786fd0eee1bc437a863f1692033c41388830d1a58ec25991ca8dfb0aa43658773119a2314404888322861f34b1d86fd019e14b4aea42638e660dac3514261a5a6478423d826104c64a544b448bf8d821aaa1dcc6c10d560ad41dc46d78d821b5a45eca6b0bb6298a45dd17d0fb922de3c793409167168c24085572cfa4b52223c9591322111a458c283050e1b9a457c101020e3cec9c78ebe81530ffc605409b813602a2456d01d038e4242013c6c707e6009c8ea489f896e04fa44ec1b324851c0e3818c96828709e41cf81429017202c5068acd0bea2aa244dc37d0d45163601b869888871634221489986e200da071c0e32c4910e60168439135d224e06495f290fb04b40f8934a835704b404c851d25da06aa0adc15b0be22c4a43cc5f703dd21de2de96ac90eb257ca31876a8457453c115919f0f39040e02581030072166a33dc6dd0db6465233ccfe1011e3fca327c64f115d18fe1f78a29169118ce19d85db2bf518063a384f6804f1f2c0134565a28644942f9937a8953197c69d44738e4a5bba1bac6af0e72198455894050c7503f607e810b0a0508fe31988b6804f1b1c35a82a50c7e0d2444e84a9084a1ba4214827f093205dc013422988ba109a0adcc7f0c0231ea0a0c40d0e7a1db43948361075621cc43a92e125021ddc33c867b237e11cc46b88dd02b6203440a88b70f1e0dd41bb970f27c244fc13e8229047e15949c8814090eb) (q (ReplayFast.packedGroup 6 0x84c1f592ed14924ecc328405b809e1a64aaf890d0d8e0cbc068404faabe24340038a1d0d8e0ff41a2931f042617ac0278a650db24ca423d874314da197c1a78a63281e299a027d31f2abe17cc5354013aabe22a402780130d3258ec3588a728027557c009890d000e2874159804f1152214c363805b0e7229bc05a80d18f12555c53540b58d8e10441978a6b14ca12e42f985010a06117406794310326197c12c405b8eea1b1c8df87792d9e29ac2f98a650e4246ec19c883b0dd1004e00980b4804f5afc535401380b62014aaf86c705ea009caab878901a229848f0832f04a6004c34c404f8d8e013c0b582b70e76597c40091be82d7557c36380b505ea1dfc06885eb01cf16f423d85a281a31b1c10940b5aabe009c05a955f0be6299205ac2f52d75013e02786c700c71e24aab8026809f557c363802724e629a4296955f004e22a4448804f20125acc34c8a65065e03b419e8a6f2d6a2be2027c0072abe287429680270eea1b1c39b873914de013c53296bf0a5e0ff453186990d8229cc35888e8809f182423d832f2a860982013d55f14d5001e00388d50431001e2678027000e013c39d80d100362434003878b25c21bcc3fe879f25024ecc2678027009e1cec06886b506921b1c46c88d711ba220c432878f237a23e403180b5085a488c2f78a6a816b0d2435a84cf004e001c027873b01a21ff43c593b325021e7c46e878f0d8e236444191bd11f2018c29688d710ca4b84379936d042205e40b585950bd617bc31085c50f35018e073806305020a1c16382c5085a0a9c26980b50f42307a073c499098210b41d9881b103a207c3f29197072a5b4c16282a3048103461a486c707f2315ca01826b01ce236446b86f5050e0ebc21487ff110620541d3879f098246f2027c007004e006c26783490d8e2424483804f237a29a41fc826b01ce0a1c1d784c10851013e00d88a7224a242a003c01b15820344013801b099e1b1c10d86990b2646f456586c707fa1cec80488d91012234408087ff000e1264024827b009e154c2f7873b2012235c43283fd285e21842cd421b8e761ad41a48acb043617bc32d421b84360ae4013878908220b0456583d9031604fc26584b9152e5694553421b81a2086446c88d50ffe220c89b85c124da2a1210cc01b00b5034600d882f224a016eaaf890c804f006c36383ff004e20bc8928264804f0ffc00d80271582325490087251575009e1ff873b00b6545c068821b004d034602d951714ba1ccc1ff86c72df6235489b926d150a133c32f8349084a0ea4569866115b21d143b584f70b5a15343c2405b899e29cc1ff86c72df623543c588d9112a1ffc35a83490e7617f432d849927664a0421484250f3e085c10c82870766207442f805b232d009e1ff86c72df623643ff84cf0d6a0d2439d85fd0cb612649008429084a1e7c37986f5042e0864143802711f24662013d6fb11ae205439d8785074e1e6200dc4cf0036198456980270f120ffc00d91e311ba1e3c267865f0d6a0d2493f84250e460ea443b401b804e1e241ff801b099e197c1a486c701a209bc30180e70852109410883a90a1221dc2968723107d039e3638831105e1e2c89296ff25c10346073801b01a229da073c4cf0cbe006c3638bff04dd034600d84cf0cbe1dd45329517149e0d9c22f8a9b153e175c13740278036133c32f86b506920b0436381c50b2e236446a88dd0ffe202444191370f1e1d240688479265224040138a7701ce1a64150830d153e18cc137447988f20346302859711ba1e3c46c888311aa44dc3ff88952d6e009c26786610d8e46f42968809003618e4a8b80d10d321e4453b8a4f0eea0d9c22f88188f2303b4291845d27e6094c19e8a7e8c73165c46e878f11b2220c46a91370ffe2254b5b80270f1618e23a4c59711aa1e2c1fc83f30c731d2453045978036133caaf85970d3229941978a6f0cc229b22cbc6c7099e197c00d83fd2abe084c9948a6484df2a9c9948ad88037006c34c826f0f120ff416083570d8e1dbc3028597119a2364aaf86392011165e15086b506922024441830d237a13d427d8e39230109be97191a12611006e2cb878925c623643ff888311aa44dc46e878f00361ad43c585ff099e197c36387490e7a545c13788770e461ccca238a5c8e931dd4539913526da2924533864786ce117a00dc01b0b8323e40138a608b2f1ad42cb801b14c20a94a1584b914d5006e3a384cf0cbe1b1c62b88d5226e49b400d85bd04de1daa2cbc4110582133c32f85c107d2493c2cb85bd2c2d165e20885c105820fa415c83d901aa0ea492f826b0b2e29ac53985d711a517063ba84cf0cbe1ccc1b3845f10ee0ea41358a6b14ce175c5394479899e197c537951714b21ccc137887681cf104406a82b90e924b6cb37847904ce00d40d080e70b82556c0c9870b22424ac443b44cf8d6a0d2412788a9114e1e2c892955f099e29ac31c96b2899f133c35a8349049e229c892955f115646d40d186c70f220ffc3c48647121b29a4b2f8a6a8c8f29941978a6114de0cf439c86468f231ad41a4824f114e4494aaf88a90f162ac431cc6ef25c229ca267c6b50692093c2c988a7224a1a641fe90091a9a094c40186c705420c3498f876f0dee1e4427e955f099e084a2c9c8a7224a1a64804873b1215133e8f08a648983042cb1343178ad6) (ReplayFast.packedGroup 6 0x585a184c2b300ce56ec1ed870b00421dd438986bf23ea31c212bc8fd00f508be0c1874083fb0acc03383db0e26008408b8225030a06743ba870b2b761afc9f591f5258e547c3608c7080cf06ac010811703e60accaaa8849111213fc03341aba5ea1c7c385802126ae06ac0fe861d0b0107f601093570eea1dc408b82b32aaa130c976809925ea0dbc0d280370d32517401a80370e26045c0f0861d0c3e0c2421996c11482201c1fe910281732afc66e85df19d9008601082b312861714638402181720acc176822f07aa00841ed81f31286223cacc91d9095500860108620817300840fe80b90c4107f6176945d25da07f497a40b984ae07cc05c425785da0acc9f595bb07b607f632982952c2d02e615980211286203c4d280b92b7613fca33887d2b3247643fc852708aa11f418884d5043e10c205cc2ed00cf067448140218c3e008415989430eea019cb0b80b901cf1d7463840b980420bb4033940901722694010959d01ce0acc033961707b6150c12b880f2812250c1ea81fd23b2069409684aba60631c20fec1fd0a56028463887310af9039e159802100ce585c1ea83db134a0bb40738043100e34aa073d409104a106cb3880b9872e23d48a7406785da0acc4a1822f0eea1ec43c1838318e215fc2ac949480430bb41598943052a12bc33b87450c3e26943ba82c10eae1d94308871f07aa0f6c0648067034207f420887a709564c4421d8035048a00dc0fc80b92d1e13c433f8021075622f453940b9a2e60382033c77505da0a5425782b30cee1d144a1861f0eae184438f83db01921d9405c84ff0e3e18b4073968f00cd18b699c814b0c6e0c4469540b985da0a5425782b30cee1d144a186110e3e0f544d283970ca62c1403a80b90835184614a877509ee22ea2b2c28304f242ea0adc56502b6321a2b8d0eb201a07a47b34021a10e00847b344e58e621a8c2b8876a85ef0bdc2728b428be313fc0d341ab83565a822b2c4310bfa17bc58744059eee40821e2ce931d6e073c76d423b99be33841e28ce104762c9420283ff2401130626085650bee17f45b2456596ea17c45b544c195d62b9c2f78ae488f707fc04f9509025a0e6a1bdc37b0e390ec65178a2d0fd21c94515802711aa1e2cb7743a78cc22ac21d1c75d06fa113215ac6bb15c5091e3988747016903063998d4b0d821ccc97380c1056a18b40a4839a81831b0497382ef05e6091c06080c300a618421a3c73d237e235c40a83a711ba1e3c46c8883049e1ba42148203074605dc26041f9868e292c0fc8a4f14aa297c52e8565118a11ea1a3ca5d14be29540fc8a4f14b61ac42eb8a510b8a1cc41a387130e3e47d44428a49076205fc220873d2c2e295cb59865f0e4a4a221a3ca5514b6297c2eb8a510eea1d74529965f11aa1e2c1a3447b94b60d1e2398a56843711ec2de923883f3297452d8a5f0d8e29543588651043607e4529421b94aa175c52885db149a0d1c10d8a4a8ca31c9452b4347868e293452d8a5514be009c46a91370f1629743588205265e1a6431fd5a50f110d1e52e85db14a90d061a08347232d18e684d8ff50b1e425a319ca97009e2b72315c65d2a1e196203bc1b300ed0cee34c863f067518a668096090f35182639e964c87470fe41d140ad815a0b9a201c73d0805146628f8518870b1c241c242658e16099204dc73f01350ee638b83b885130fe4439422b851208aa0a2c10d0289048e0408122897f12fca0e45d1891a1e522e0c6a70da1101e3ba88fa84e3101c13844878232121a201c4030d11165ea388d388a33044c28c4595805219c22c9cf111d2607a475b443983d607b47964073a4825cf2011c36b00461bec3d98072886710cc21c452fa5ce0c6ca9344698b0e11a2281c5b711650d4e188860b06a50c9628a83250da21c6a267c28d2e2d12d638687170b4911e63fb8195031a2b9a1c2c7110aae0e12234c2ab1665117e30b892e88870ab4112432986521e22216c1df088500561a5834900290e0e1c192d087db0b74b7443d982ea00ec24b8c3a876725b49d44395899221ea197c62b0c524842186c7f92b790a6614c83ec85eb3f3c7ce81dd1f1d0b660e08fcf1f1607a478f42c7a1ea40540f48f6c854f23fc7d2429f9f7e06f4844428192aa0d72137c27f20da0a0c13c907908da41ca132c71306fa1f7a130cd0904b309640f181df1e5d09667a181e91fc5086e39887750e8e155c3ae85b9089a4b5447d84f70762497c22880850ba219dcb0b42198cbe581a0c9c6c70d9232da027c04f099231c2027c04f15c2176c566416b89ee105a027c7b7009e05ac10c80270326236210cc5eb02d60d3c26485c50e62084e05092d483271d1c2e284b50d92215c280845d05b105ae3db804f100e064c56091cd2e26236456c88830e8a0a7c36d816a83271edc2ed804f03261d144168ab88327176c55c85db239a5c4c46c8ac711061a6c32f86c9096a215c280845d25b605ae8fe869881a32adc0038a22816b4b548ca82d880c7289c0038acc80b7004c9d9404f8a5e1d4c4f94013918a1e2c8928012804f004caaf804f14c2009c34c846914e5009e363955f009e29841f991bf192a084c0138a65065e018a013d55f009e29841f98026809f001caaf8a1d00261e2c027869900b62994971878908224bb452493b314e5016eaaf8007143a004c3c586c700b6))))) (q (q (q (ReplayFast.packedGroup 6 0x10d678e81b31e35106625c88790fa61f5c8ee88dd0ba61be4b3b425b84b606f40df8ea887e324c42ef892a871f17942ec89ce828f155c3a383f080370ff41c7814709460e3c20c92cf08e2006a20cc7890bbe2bfa0a3c3fd071e155c2db8419028e177c2f58aff0bfe10d439c9417259d051e1fe838f0bd616dc0a384f11165051e1fe838f0b6e106401b873325aa17ac2ab84b3086a1ce4366970d17fe2e3c60381472c3912ce2ef841987fa001c538438f883212cc021838e896708ec3184419883229a40218afd184a11c61ff85ab0dde505a20cc4190d8e4b3a20cc73b056a06021fecb5516a6177c50e43f1801616fc2d243a78aba1c242d1917b2d590e662dd84710b450c9620c8587034e210430b905e858b418c7ea81b51e2d0b0e81881b91da10a8e75f903905860e2481842a1910634ecafc4297906e1df2120c325106508fe18181a4846f105c2aa421dab7606843824033806600ac01142198c2a105a07fc527158502a629c899507e202a204ad40d052e0f72028c85b11e5012639c83a68083014410e804107fa0d2435a86c7009230f4aaf873d11b22ac44418007237a505c04a4049843a0ff436387450432012436c930b11b2315c07f91c0809308741fe862506921ad4363876f182e545caaf873d2cc609ac5f088d911ae2ac40248c4b073213dc3ff854d047e08da10cc3fd06921ad410c8c172a2e1cf41358be115620ea439984b28433478410c932881b70a843ff876918c5025615086c70ede2024b2a95fd0202025406d87b510a2132cb11421d85420ff431286b50d8e1dbc10e963b1152229c450912510065aec27e95fc843b0a841fe86250d6a1b1c3b7821d11b25aec27984fb11422014468421d85422024b6884f52bf9014636380070ade15dc11891bd030212641a486b52a2e557c1fc826b11b223741d783ad0ffe22543c7879f05960b1421482a3043a09043f687e510e22e243c9866f00a24fca2bbc6c70b3115be1a485b90ade1b1c2148577105d16e60df80068b33229c2bbd12518ae06022b7c3f9030107560ea8ff11e9e079c8414569809e1faa295c6ff0f11149e0038a248a2f2a640038a2089d70d2436388d911ba220c3c791bd046210a4212849902160a1cb0d423b838a17f42fb823a81d3569407444b7896e17d46558811196d12de59987fb1685117e5e98bf717e6557c46a878b17ea4a045f7435986b2443c2b78fd686b315ac2b48fd0867716f430295ac865f117c42242618bbe1e6a119c6b715a1037606e826110723d22109c37f260a08ca0e5c1cb20a256e484141d592ce073c0ea419b9ed6076c8094199aa12190a065c33b0b8e032a0cbcc710a2e065c2db873104260d3a0cbc4eb15c22b2c15b8add2cbe23645428a97096e04fc0cd8199031618cc278883b0bde145c0cb81c5123e248c197869901da1b74380861f044647e42918fb30d4a02843d584d4865f220c40483592c765a1c080832e8a2f065c27586070c65065e2758ae115962a5c25b8a8518e21e242fb81972646513456087f90c0618ca275c4eb0bb62a6454a802711aa1e2c9408a9089d72b34564802711aa11563c5928115891076051841c8887125c979441d840e1e221fac73311350f5e3a687670fdd0cce3d1956a865b2a3c0278ac881371b7404d418194da30e42ef8c2a8113022404087c7004a18bc0c0426d82d209b215fc1830d890a6e8ac809f06b6168a14bc2bf006907c614d818083070a5c32240d5918e060c06a83eb25da07c41fc8a1c83e3060c00383f914e1060e53a83f70f12088c06a83eb118e4bb446f82ad05720f7428e81f103060ed419186a115be5aac02791b9277e2a62191c6370b522b7c0278a9881ab0ab406a88c6855b1a6433383f514e903560c1844307d655a44f592b1055a07e419680d5057207c433183dd0e3e1d9c3af81e107f229cc02d8a7084db013401d886684b316e4252422f8bbe1e22106c03703f107ee327889911ed070611081fb02fa0614106861f03f6062c0be8789038206dc75384970c2e21142e683231275083675481b70f1107ee0fd81df041a187c30b8f14841b06140be81fb03ba077c09581db009a062c0c180850c2e3aac4228f171e023a5c788856b29a63bec141810d2a5d07ee0be818502ce3a6475d90d10ad61f04431861f109e3ae20e0c1b71d3105ce12c81eb03da0794791411f892e566c2f18350802322cc188400b806e08940889599033a15dc117958b023e5a840a6812f0262462c017801100ca002c3a2826d07c60fa41eb82b308360bbc96382f0802300bc01b92f1082e00040088269233e09b419987450d4e1a8a008c6930c36004208fc61d006e089408f811101f256640ce8577045e562c0fd86170a2e346c0d58173050611dc20e820d1f8a0704784420d892e083220ecf0703823f0a106d1310f32087c2b19443197107ee01b9599033a15dc117958b08aa185c42281fb041a2dec20e848889871b0427544558c3a00dc112811f022256640ce857708a912be1478c7088ab11542f5844d0957168ca21830088ab17ac18882f71f66572c0adc5e702b50c267e381c11e150c062778c7085df1a3c61f422f806e110a0d5c5991de1019e30e82b303fa06ac26c81f70822019cadd803707b600841b793eb022e0c2436086430d320bbc8ce822f0602201cb8a82212ab2) (ReplayFast.packedGroup 6 0x33c023938f005e091c49c8649092e00bc0db818f0c0a180c30b80cf008e4e3c6a48019128e04bc0438f2502de00f430b86050c06011c9c780190c26033c017818f036e251c4b7812f005203142b6855f0b12354c1c083890f3625f407b40878032180c30b80cf0c0a011c9c78d49005e06dc4a3812f0abe021c3998d530d66290427c80ae810f00bc30b80cf0c0a180c023938f003235240c781b7128e04bc01ec087005e063c2f586050c06185c0678047271e352401e845e810f1d7403d403d967a1d741c8402f8c0a180c023938f003200a401780cf0c26185c30785891e764104821804b020200f44ef8f91018a00ec0ba856b25220d44141827d206e0924818403d8c1e185c06790430c2641043028603008e4e3c79d85eb1a9200640148589010e40e47ec816f012e0fac09c8f3b0202012c05580c507d2070c42e82e50fa240c4892803d04fa0d4408f91f32c29021e097855f0e66354c35997111481011e00c80cf008e184c30b860f0c0618142f5832f0ac2170c043893900ee037c0d680f503b63afc26980b7148231c427c84ef288602ba043c02901e2484c03f80f9042a06442b0858901ea01340b780871d7e410401c809306a20a0c13b9037099e40ca049c1910ac2158c2f285d918e205549eb83890546024c5b9408781ea05bc02680df0b12063c0dc81dd1dbe3b6c24b83271da609dc04380f7871e44c2043c12f0eba1e6a00cc0cf0c2e180c3028019271e021c06fc0f71b5606e469440878c0a180c3098019019e17ac9c7832f02a6158c30b85612a7e04ec30785c3008e0be42c48087096206cc0df8ecb1d5e125c0e885af1d9221a41938ec104f20e7c08140878bd6033c302860300324e3c197861302a6155c2b186170ac254fc09d860f0b86011c2c480f5009a05bc06f859f07ea0534043808500fe03c4a8a802d057611fc36d86ab031a06444b1828303621b0416980a1099a1fd499b41b1836215820c6c2d106b9037e067860f0c2e18143018019271e170c2f5832f01ea05bc026861302a6158c2b0953f0276011c2c490a701be0df41c482c3007a09fc99b80f912c6545419088b905a20f920a9d38f029e021c03f84af01e1037e2f580cf0c0a180c00c938f065e09640a94019819e184c30b860f0c06181406f82151a9200642cf859d012e24e40c681b7128e091c1fa81530e621eba0c6c0970b12410c4578fd9092e05bc0c682750b5e158c0b5815284eb21bc81c8fd92a7e0fd40e483e927620b94818418d9fb205bc4b7809713be251c01d856b02d64cdc1f482df05ca13b442e4019831a3cec81f9041208613e400c8a410992158c02c8fd8831b0634123cf5103b619e20c6c1b7031e06346a48947085e155c26d83850f3602142f2888b18b627b4add8b73069218a211ccdcf036637c20e5cdcb036637b206fc0cf0c26185c30786030bd60cbc2e18d4901bd03de0d980f681bf158449c8077035a03d40ed8ebf09a602dc5208c7102a613e4277873306fa037c05740b782de125c2c485630aae16bc4358059247e02bc05b859f058206c61fa83e881eb3f640dc8eb0819f011c30986170c1e180c30285890bc254240678019148213242b180f5036222240969171277e07fc258826312ba072c3df83e9211e06fc78441cb888e4bdc4de41b18c06113452040f5834e0d9c2f0875c819f033c2ef85e50f36155c0238605034e0ae48ec85e10c1e180c07a86db11ce1d742268731116a0f4423d961722f60cda07ac60f0c06091a067c0f51a0a4b8c46b880d1a0a0ffc10a86052a12069c309861718621cf40678d0118e21e6ca0b934316e62fd436095810e0903d6302861701ea5cf410a9563019d03d625c85d9034e062c2f586d301ea555c10a88d523ba174c2a6874709ee2f9459e839081eb08541ff80cf834e17843ae83cd0c45011e30986170c1e180c302804701ea033c0c581a72a1248940d88bbb179e176420d8bc11752155c4ad89570bd6162410a83ff0832426c7a98227251e05bc06993370b3e09cc27b92c7170a08e483641b18c06011c07a85df177a2ed4b5e92e281eb2e8c2ef8ba4819f1814067841b01e903de0df8d2481eb011c30b86030c0a17ac04b938f065e03dc1c081cb0af21f9c0d840cf8c2e180c3028561271e03d404b40af819e02bc3f941ad9e7606e47454047808e03d6302841a808f185c02380f5035a0fec2aa41ad8c2e18140d381ad2d4a0fec05641ad8c2e0a7c204840f04e903d63018605008e464430b80970bc2069c1ab933b25da1d1c38740d7886a06f42c140478c26185c30786030c0a17ac2c483432642103c46a91370f1611c402385df0bca179cb2882a701ae4a0462a40d78bbe55d407a809701ae02b49df812d0c8606b2153c999132e0cfa06bc5e50bbe1e6c2ab88890ebd011e30186170686103c23886130c1e18142f58589064a03d404b856d088e011c44482a7007606f44b7909b0ad60cfa023c0972aea02b4b3f953d096212cc042826912e6011c17f8283007206fc26982271ea6035cacd44b3825a1dd48b983a3029d03d63ba938f01ea48949778561125e01fc13283dc864b069c1928469012e06fc9c78ec888e344cc02243438c26185c30785892c2a0d0c5008a05067d0d0eb0a86130c2e183c2c485df13b2275419fc21507f641e47fa909921360cfc1a1816f06a1)) (q (ReplayFast.packedGroup 6 0x1862a985e910c201b2027c04f0206047c56a404f82f2013c0fc805b0fe229c2027c179009e2b442a08a70809f009c46a878b2502090c557802711aa1e2c940813709e2013c54885c502f2009c46a878b026e1b4c1f986b1104244dc46183bd25022364441812f017a115448886ff0be61e240c083470672030403083a30c0a12d2030c6b102f2081434c86d3104206042e2868b0e6613c415b886d159e1d1403e86db0c56094c20183a908461dac32f950f0ce61a6c378852d093a18e403080c308b105963588232826f04dc0b28a71004e23543c59281030105960bc813702ca0d9439e854127121a640bc8ac50dfe18fc452416594ca15045504137825e2aa405585db153204dcb838d3715a904be463817907620efc46a812f02ca061c56f4165800e478c56b412f876206340bc819702ca04bc552868d15bd04be3e4812e82cb05e430386d92b4a1a641548164831b05e43c4818d145e1bfc513418d82f20f043e48187825e065a0bcca8515062a1c53f96bd004d059656e8adf112e2a0a0aac5df181d054e5648add0bb62a52007c5ed001e174488d414d81460f2c263412f86922b8409788cd11062b54392813705421a1c8ea41378cbe040a097cae125022b52092c77507be00ca08fcadf01ee036606c80ce81ef0784570865f0eca033c2a6871f0aae156c25d8ac3159a15cc0a58125145e03dc08f412595c21adc392834925c228ec4a688cd0d0e1ffc44182a105965614375411f95c21c9441440f795c206ec14a824506460c2c07b4103819e03640f08acd0aae2b0c2ad85590e221c7c2a685c50e622b7c570940912ca29d41d483b706462b54392867d150e10f40819427145e0f7cadd92ed0bb62a6436080c12b021a0c24382b082072b843928a7507d60fdc15692ed012a46343c48a2f03420dfc1c092e1073615fc46695d90882232206cc1e115be03640fc40f78bb62a6206ccae12766232c2ab8ac30a9a1db456a853314e9033e5708adf03c217143af813901b207e439493b3119620340678a7481b3078439885c50afa110406c83b501ee040c3b540d983c21714398857d08822b8406c81e10b8a1d7c0a583230e6215f456f8ae1020613dc3b588c707520decb8b8e5d1caa1b8c9388ad4820707842e287310afa11045708adf0e8a2b6c6ab8ad481ef2b8406cc65f129a2b52067c3612c2102ae566807b815602bc01b80cf01b213a403d86210e664bfc0a592d50e8e0d3c91080f712ca16a4a4a40f78882341432f894d19f1036602180ae819f02bc05bc5bd008502be59a80b701b201ec67c8d03015e1cc496b80ce81b334142f2879b0bce321c67080ab016e2cd410a8d0301b2184c29f8311092a30ca06cc731166a085468286210c1612f467c8725015e033c220857f09de5b2c4448aab16ea025c1f5844e819f341494088cf0f1e253432f876b07524f8461940b78b8a01ea055cd030156010c59a82111a0a30cc1fb80b716ea113c3928cf8816f341459a8c332dce2fdc1fb821119f24a0446288cf22861e3cb15842918ba185c19c83df03f902be3988d050e221d1467f8d590af902ae03d80030ff1027641192ec81271dd432340878a4a129430540598b8a26cc3af404d83d2074a023c2b925dd00f60e688ad20b500be0038a2c80330dbc01a401785ba0c52007c4990936123a001c605001e54240d385e10032184c30b860f0b120ca41f889d70ac6132400181bf008e222409684ef277e07fc2bd819912ba00bc4de8eb51e1211dc748816f06a201641398f0504961acc77488b504fe3bfa001c60500320ca400781a70bc2005c01e860500320ca44eb84c90ac6003ca8481a70bc2184c30b860f0b12011c444812d09de4efc0ff857b033225748478ff31ea2125c02c8003211609cc359824b116a41ac13f9080807b184c30b908d005f181400c8329001e069c2f08017879a1d72007c0190c26185c30786030c0a162401e83290ac6011c0498017001e3fe48208187010e00bc84684cd214a02ac8ca40178b12183c30b8613003200f430283290ac6180c02380930aae021c01780af211d003e2c4860f0c2e184c00c803d0c0a0ca42b1860313ae024c26483f1092e02dc4578fd9009a05bc92d80030b5e0494007801704e621a443788eb248a1f0c426903d02ca14f40678561271e02742718f3b00b2036481f82550682465481983132069033e302860f0c2e184c01e8019008e3f642c483290ac6024ca9f8087206e0df49d8917d206102de2c4860f0c2e184c00c803d0c0a0ca42b18603008e024c2ab8187010e00bc0578ff28127072c11c8dab0b0a362201ec60500320ca42ab81b30c26183c301803d0126415c6e58087015f1c2c38980b50156169a049c03d008e181400c89d709920ca42ab856303660fc430b860f0c0616240858093010e1c2c38980b50b4e02ac2b090591fc24e3c24b81790b5e013492d8f41266e21a4437800f04e6491442680d90a7a0be41a291ad209502ae389870b008e181400c83290aae275ca9f83f510ee0f8c1f4864b06da190a049c10b03661a0411c8d852a7e125c0bc804d1b764cdc211827f04f236dc6d7846d1b65021e30280190eba0ca2023c60500321134194403d8c0a006419485570c1e00bc8fa8136805f181400c83290c2e04bc0a4875d00ca1a0200cc2150c0a180c30786170c26) (q (ReplayFast.packedGroup 6 0x1e436e81570e8a2ceca1e813f2b760fbc0c58b11113e2cca0abc75d00f213c459587891686470446e878f11ae219446c88830d8e24cc49886a30a9a2ccc17b85dd16221c845748349046246f443082970cda19ac233407d96862c0c39e83f923822364441888d166e1abc0e88b2300fa07f459d81570cbe08c40fd41fd8d5e50f433081fb827e18ec35c823522aa2c420abc07d008207441b3873316862c0c3ba87450db60294ace95bb15d2461413583a907261dac3678e28808307445a1841b15e64bb40208ae8814b1dd43a2873301920d9c35186db084e567421d8267006a01bc052933925ee1acc26e815708e901f60e8836716862c0c39e83f9166e1abc19c804915622cec32f81d325da2ba41ab9121057201f41ee96ab2d3e001c12f8ea283a7106c18f890483a3006c5818b0716861f8c234806083431b8417840e98036048c0fe835703f607445e780e916964afc5cb8bbb0c0a1ad439e951721c21d1cad78ab1170a17cc22281a1079e197c1b38ba50e0a4ca40e941fda5da16320fdc0430d31048e09181d18d3213a402181cd8ff20602091c58d0246074434c412383f60fac00d8b972896255c4ad858d039a0d9c3ba8b4b257e236444186c7237a14b446e878f038a13ac21484e90422048a0fdc69909d214140f7c7f9008507361b387750d320734282875d0085073634c83df0e660fac00d81cd172e2d2c95f873d0d6a09ac55887cd0085073600d83eb0d320d9c3ba941f118a4494a2591c123c61cec5c98b8d287207345c541d38e66084c43b41cd8bae2e3a00cc36d0031072e18d916f21a5070e00d92bf069204da0c7c8e30c810596805904f03b63d92024c6af009101360f5804c80bf017c48f4153838a07ea0a0c71904c903ce38b83848173156425f404f87be1b5200dc01b028203cc2ef8ade8037006c0a085f701e64b3c0e58ad102ca1c94a85401b838602e40c78c1b01e6054c0278a71039a006a0e8c11f0085054e62180b981e602e42ef814081732b7c05c8aa503860744ad2815283a303cc39e8699201223543c5928115a1072e0a085df01e502e602780b90386072c5bf8adf039b010c08f8036839703cc0a085f30da6177c0b28ad10e4a511c39e8a70809f050407985df009d02e605c8b41039a23148a181cb1672319a0e5c1d10eea063c66a80f30e8e155c3ae844d09ee310c1af81390396300a0e6c0f32502343205cc1410be61b4c0e680f30bbe03cc05c873b056a2b420e6c1cd038507460218ade839b128c0798141031e177c55941cb875617ea0a0c1cb166205040218ac88397340c0a08cdd01e6072c8ff4141985e063c079879b0aae07340e88b310e8e13dc5f98141015507466818c2f03a2074c5dc91eb039723543c581ca83a7073420892ed113907460e6818f0f36155c5b881d103a618045f941d39a06073461780f30e520a243048339237632a20e8cb71185e340c39e80f317725c3456441cd98b230bc07985131a05072e079928119e9070e3c480f30bbe2cc20c7d60901e734040798add000617643fc8cd281e731040798b3f00862b72079c0f31a2d058e07285451f6503ce6808ced0bfa2b740c7821501e61d643e9868502c506ee5f1908e83630dcc1c681f8835b0c9cad9416d8a320c3a0b4c16d02d23ef20ccc2d90b25065e4b191590211061e1498382827f04dc5744079830e01e458889f10f1101e603c818716864a945958197166e473446a91dd11b222542e287890e661abc9838b3b0e8a04fc32f876b16662c0c1d485530972350439a413fa39a236444187890d9247541278ae90672030459983df09720aac09f4079830e2d0c595819715ee473446b873b0ede2cdc599855300f22c0a0c3c199032e06b44629125239a061a0d6d2810f12177c5974199845e2cd20cbc7891636177c58b418d8c0a0822047c8e5011e18f20c3d55f15f906062ef85e50f35055e16782d5004101ee2ef807a828f010c1d84137876204dc2f285df0f3602bc0a38b6523fe23543c592810fd1051e0a38557026e0ff41fb874709ee055c20b804f034e11e482a4147828e1d1c39884070b6e4b54226844124be21dc32f8b20828f0f9c09b804f042a000c0d38479028e40e20abc3e509ee0fa209bc7890bbe2b9a097c7252401049601b8060811302244b2412387ae188208fc21d0e8e049207ec21702ae07ba02fc05f122101562af8055077103a61fc8b9681b7010c03040c38d96036a05ec6b10d5e2b4a036c7250e4e2aba030c197009e2b8456e802711aa05e45698061156a1cac3128a7315960d9439e957080c3013c5708add004e23644418007145a05e41f98061154e2b2c036834501d214aa036d70708a21b04ae680c30b8a02f439886af049e012432f8ad90e8a1b6498a879d0cb21dac306812302fe1eb4138406182f2013c5708add07e6009c46c86af0c4a097434c811f0ac6132446e878f11ae219444188570d8e248c48f8a730e7a1f8c8d4868b1596575c2f980fd06960d3409786e50a6201b40308747056d04be33086e315b208a428040fd8d5e1b1c101824f08520ebc1d6866b01fa166a08fc04f15ba2b8401388d911061abc363865f0dca14c4b02834d06961d2c539806d8b8a158c264804f15c22b7401388dd0f1e235c432817907e6248c48f873d0fc62b2caeb85f30f12018415b860523ed) (ReplayFast.packedGroup 6 0xf602082f7047601ea016d1610eea01040168e651ba60ffc1f0402d808200b40f281df1b3100b60208dc303d63612014c04100521dd420b8b0880530104051803d0b7a00f40358047019a010431085a326ce09041ad851109421a3c34b801b005a00ac014850313ce05c41ed80752a7e261402a81c70692108c5b1813716e620d41d8403d8082011c03580c301e200f417d874d09ed03c6add887e8187010431080cd00361b8406180f106a6279c07b40f18a7e04fc031c5170762018c2ed800715c1030e0208621019a090400d806b0dc256ec36080f1018604fc0e381f901b2016c1d58a7281e30d4c31980e783f2016c06c406b882e0332023c6e1008e24bc030404780d6011c0668241255e1a3c09186190b46144400d89e701f501ae2848046807b0fa401e40478dc201040738047007a0fa431085c50b92130c638404781ce04940358047019a03c41ed82410d1e4abc09283e902471af463885c50afe32d43af40f1824a033402083c70079039e3708733125e0184add80f10c42006c07385810246090434e41238b0215fc21b93da81f71b84497804101ef26141a483b081e31b8449780612b76171400d80e78762001c0f040dd82ea0eca023c69f0d52011c15c85c10a41013607b804c817731ac20240a583aa12c449b83c5007218d40df826f1ea6089c84d863901f644c2026c04d1e5e075c7fa408982e60372043c7110e3e02140444017802e003e1e5801b05660084179880f12862694176800f01ce02ec20d8745072e1ccc3078087045602943b580a1030e15fa043c60f0c264f34224808701560cb431985d70ad1039e8a780bb85de106a007c15b0796027c0108613032e0acc4a183d100361dd4160823f001e19fc4ba86e3139202ec3d488512c4613c4073860a801f0f2c1e8841b064e048c002877505da027c11f815b056600843078613032e250c0ab800f0c1603c43ae86fd010601fc22d87eb02a20d62007c8f109e2146c4ba8919001e12c4acd4157813e055a091c0210c2626943ba87450cb2197432f87570a361acc091415b8796027c01086130eea08fc33f84d312e903860708ccc82af1d5c3a584d6827701040e486e10275051e903860a815f02bc2ef8566827f010442c815b05ed019e020860b00ce131a09ec3df0c2e027403381338826562c0be84fe824701043058067004218849c78763124d03ae425831d2675031604c8041018a04cc97b87dd088e0114371818e81c3108418240c381861dd40ab40c38e9e1d9c3ad8157027a14fc06183d10d4632d48b880e08187187c0618701082d030e061853f027a006c30f81470e9e1d6c3b283c9078e1a8c091956f0dba0104051850b26ea1c6c07586c305a631c415e8052824714fc644861f0a5a0fac20d80e916da010c28885150cae05dc0fc80d9192a1312061c5430a8a04f430f81230c1a0a340bf89df018610749f581ad04d1048e00d853f1912187c0a387650a5a0fac6a7803d00821c0419e8123027e14b409e853f191205dc1d48b2d068a49c45fd4177827e564c68a8c05102e311209fc345027d055e09e8124828f1fe40d7413f8d8e215441e40cd819a0824020410bacfe2784085413d8a86151432a4139858e10e480e81e71ee5049609281a70185042e9728ff28207073c74840019356000447086e3143d03de02681d903da3c92061c3e3018604940208627024a105a061c0610c2e0f8c061905b001605f46b340c3824a01040618061024a03dc6df8f410dc2040c0be85f8820703dc7a08111024a089207bc061024a01040ef800b02fa3cb46ca86e10815030e0f181e91fc102ae001860a80fb0984030401f808201f400f84150eda0fac07486cb068a02ac39396152dde500c90085ab0dda23341fe86f71012030c50195e714764174b5c40ab86ce1dd4055875d008602c400381468163040c07b8ad481570604068401f8082104403e801f0156010c0bc40ab882218140e6817880fb007c1f58733008201f436380ab08222d6460486b506921cf4a258ab111b2237432f88830f1e46f429680b10c0a142443b8211085502c600f8041016201f2055c041003e01f405580b1808600ba055c07d01564afc017836301d21ccc30283eb0b7a0e44a2588d911ba220c3c79237084a08441d48621095221da055c02f09d207ba03ecc690eea0d9cb9e875d00862b8200fc07d069201f415286b5003e0eec1f58139082a311493688270ffe0b2c0558c8f01620182055c0412b4a02ac5008a05032632dc15286b50ee612e4b258831115210a421286e70dd205dc08582870932166c0ca95e4827301f400f83eb0e6604e436382a50d6a0eec020877b03461f2c41788a70cbe10a4212942b0dd205dc1d484b909321f8443b805c82731b1c15291a9186101f600f8b7307fa007c5c083bb07d6512c46a913708de018200fc01f077601ec030401f87d61b1c00f83fd0d8e007cb2287250fd1010600d878900fa02bc0208aff2d9a500c3928b2e80fb1e242ef804080f34484b4b404180362cdc5818b4307f21cf43b791c111aa010457b85b10e5a153403c8b230e622d0c57b873d07f2470446b83ab06c220341bb81390b9501e65818b430e7a0fe48e0804115ee0eac1b088d7101a04f43c4404196862c0c39e83f9238223644418b3703a21dd4399836700820ae403e875d1656)))) (q (q (ReplayFast.packedGroup 6 0xf441e580410eea028429f80c328d2222404c81a5026a0002061c037024a02ac050853f07a60f441e583eb23b254243ba93bf015a13bc09693550e3a11440ff954905d1028602b803f006e049405583cb07d6553c05689c9025a551c06586c30a9500fe02b8125079600dcac6803e80af049400d83d1079600dca8487750142030c0668057015d033609283cb07d6194c04291730c2e02b2061c003008231e4abc8889273a1c5404c80590232069499c80018fba0002050c125006e006c05583d307964764a84877507de1b0429f97070a3e4efcac08889034a0164050929708ad028601b80411c4e527430b800080af023419c8037003602ac02b82e30d5a04941e983d107960fac2f587750c2e184c30796bb015a112446c917126aa02844418703049e197c2724057806e049405583d307960fac3ba95a708c2185c056812d22e6069404d933a807f4254890803e80ab015c5c3805500ae0494061836f019a185c020934b0271033602b805501861c7c38596a103ea0334148917c819b083401b81b10fb20ab430e833b0b02067c63840c3824a5174b50924f25ea571447793d1006e0ab40d8405780aa047402b8367057e463202bc0c303ea033406d830d0186033430e80db2e32015c24f84a103ea0e649b3915b08c2036cb3d8300819b030c06d861d018608840fa811d26ce5c648c18183127e519c0798334818704cc0d34055823a16cc0f987cf0be2185c0f9819d2d5607cc08e87cf011a56ac02a831f018501560f991d92a1204742d9808d008215c409283d12b1606142f087cf2b3256ac58e831f00aa0c4423e8f7321f6431487f8fc7203a087c246803b024e050c1cf80d3182501563ae95ad00aa31c2061c1250bc21c8417e869502463eca01fc03f22e61582059c3ff2ac502c6207840d172d028e030800700b607e41ef8136809b069c0044029834e00a2023ca3f02aa3042012c29d004900b602680e0802b00b42de8014805b00542c480472046417c095802d0082033488381610f8a1ee48688fcf02fa0246079833a802b00b402080cd008e408c10882210086036c30e861f21ea441400a81412ab6024200ad10702de00547e74047805a010410780cd0422011c0218061100e03b4048c0e9003648dc4179125004e022605880d8808f03340168041044216242de81a90e8e1fe4383861f008e018404487611fc502260448f991f9a10b47e54089836e112c0a9404789024d9c03883dc805b07140044015871616d2004c0470011003609b8a2c80130034051802d00520104004801501121b8404880b301ba033c06a81dd2026402c141810501de0bd409480c30ad654ba077c8130051033e00a80dd21c2408c02080a3005a022437080910012003401488130a6a0bd4877831705061ee41ec80ce81bb01040518015005a02243708091001a00a4ac5817d05ea43443de87a50eaa030c0ee80cf8c3e4412061c61f205502ce02080a3002a00b404486e1012200a40da881305e9024675e81dd1e21005604880c30012003405180290082187c067854f01ba041c269956b0f461ea442887bb21a202cc0be958b02ca051400a817b02de066c3b2902e802b134c24b81072ad61ea4428853d0072005206ecf7d03b640aa067c00d014600a402081170b9e45ac67580b30ad643443e088630c3e033c0ed884f1ef9033e86887c110c615ac427902a818702440518029008206e40db854f0b9e02ce79081db1f1d0246014802d0dc2204c4228029005a1b840518111044a07040ce94d30a6a204c00680c319d6002430f80b3019e0414141809120563e3c24b812906f1033e7dc90e50ad6134c06e409185060242059cfbd21e2211c2b580dc8123041401c80911fa6134c22183328123041404880cf058215ac05940cf87ca0fa41e383710726118c13687bd0936124c24b87a5223a442c1ca9582818700a4051802d0dc2044411281c10122003429a8813033a4074a6990d9020a3f1c2d68cbf01660b041289456801b00a430e80f101ee4464014802d0146030c78b95990036134c06787f918e207849eb84ef051e4efc00383b1001a0fbc8ca80ef2ca60b32006d443001903be3fc8a40819f00a401680a301863c5c07b9119020e134cab587a910a21e8c3dd801b2b3203ec00680cf0a6e588c248911f221a192ca2192d90142158c81695b501de204c7ea40cf88ba13c4364847d25b210ec27780cf08621004547400d8e8a00a401680a301863c5c083956b0f5221440ce959900824454245800d0a6e3dfc27893531a0e0c9c195931125b503ee014802d0146030c78b9119020e00e40ce9599008203ec29b84f10906002416688130a6a4d4c683902d02d243cc19394d30aca1e5a07dc48b092244548b4910c81ef187c01440f1814600b40148041018640b416281db10263dfa061c0410dc21682051c029008e030c004802d0c3a187c00d906320c2125c051904f021a1b8c83287570e961d94829817b05061e642b1856b0dbe3e72061c03b00723e742e78ece8147011c014861f20c21874831958d2b16059c0be8fe91f3a15ac2da832f05be416a023c02d0052187430f80c30dc2044440980a30b46141c0238c7081870104044841b0052187c30e80a30b461fe403dcc7100f619ecad040a3808200f41aa407b98e256d4405806b830212da023cb1f09cd) (ReplayFast.packedGroup 6 0x6041c884330b2a11acb9e944b006a008c46e88b706d100560098617002a002c0098017003200dc00e8043089a00ba010c00b0026005c00c8037003a010c22681c507ca007c2c8805100e6175c03e401d838a02742c583670a3a007c1ee40198026005c30b861d0c3e002c004804d2b3247642f0851d2af202643b8858b034a04d4ad686d70a46006497b805500cd006600980170c2e002430e8099034a04d4ad6861f0bc21dc4005804d0b1656648ec851d2af21b5c291831100321f7402c804107aa5a940c080b31559005e00986170c3a187c00b87f90ebe010c0049509049a01bc04f801d25ee0c241888fb3043100760098617002e1fe402180090c3a1d7c126809f2a1201bc2ad939f033a013402091f50c3e0f54036803d2b1a12244d180af081a011a00bc01d0086004c30b8009002e4bdc020825704760ffc244401d8026185c30e861f0955005e00986170c3a187c18480170eea17e402a80210356007424087470b464d9c03880c9011613640d2841b013e01ea00ec0430692130200bc0130c2e187430f800b024a013402e82212e320cec043893f0601004e00e8041002600a401380170159009e00e80130052009c8ec85e10082026437081a50032131c01683031601004e013801d0bc201040098303034e06940ff80991181004e013801d0006183c30985e1001606240098031009213849ce858b2d4a0b8c0a38781053223b4b0b92f4809300c4013801d0bc2010400582e71182221c0b682e1074100c6013801d082e0122009c027003a183c0c4803100260126054805b1d45004e013801d0006184c2f0804100920f3c00988c1018a016499c4013803a009c018860f0bc2002c964809f0026563c3ab874b08b2542443a4049804e007430985e100820b9c370805e8063184c97b800e804f007402089df125e0024307861313a200c406b804b020201243ba8061078e015c948894700d206dc0de802713fe0a0c3b2813a80c3025c0204049803a0122018c92f003a1b849c78775270202a42aa401d808613a401b800b0a1a02dc00e402f80a2177c039401d8e66168c9b384a10caa21dc0c4823c8017002c08d861f0c26045400e80370e66186402192ff01061524497802f0062114c4c793d50b12137c0258121133e096c173854501f20f94030841500d2168c94c828522ce52dc4ce40618016046c30f82e7005e0f9409081151d460abc183402f8016187c3098115023600745b682e6803b01040178028801701fc0408061003a187430b8223023a0444005804d00121784036830909fe0c0c0d286750836013c008806a80db0024a848041009a4bdc1e7815f0332003600685df01c500760318061125e178402082e725ee18d4751809f022602a400b83cd00060074126933880c303e403f80810106045c08c810f00c2274494880630082002406b860f009601a44a381b7037a27fc3b2802705060562030c11700c2018e274850900850186041808100fe043c08c8117008217840d3805f079600b402c80c500064ce202fc4c7001e042a02dc099024a57241b58a430c99015e08c82df05020fa2027c1630135012605482368077071400f820a80670534016402f91020b9a013c03b037a06dc821856b094d00763ee8012802f3eac0ec81eb15e9004e00386e12a0e25e2006c0b1179e102462240078036009c02d8013003a005c020800703c25abc46a878b00da5bba003c05b002e018401795bb001a001c044402f80b6004c00e8061004e00bc03192ed07d60224019873b025d00ce4528ac4805f062c009801700820d542e2856300b6007403080270d62022436388a30e76236446a88db111a220c3c587d500be028c00383ff08e603f40068913027a4bb4060804f06720b6c0468ab10cb60a5c1018a7d037612644588798803b2b0c00e80fe802f02240098c950d8e016c03083670eea009c358802f2a8a0f5c34c82ad237e23644418017027a10fc232402f80c2016c1ef8017800e0ec2009c061005e005c302805b004e1ac408f87f901a21c9c0098776802f0184017805b0e8e1dd41b384f70df61574003800d2b7604f497683df0066008c03784ad0836026400b402f80b6018404981e0804f0184570802f00b602f41b3877507be0f5c97682b3027a012434c8ae1004e2364441963b0a5a5124310404995c2016c1b38775057200bc01392ed07be23641f583d715a6223402b86330d82028456c804906ea0ce40608ab4814356ec3ba87332a521b6c3a280c904c5015e570805b005e4bb420895bb03161a440658057152d016e0738ae100b62b043b781f91596597c2a988d714e614cc569405b824a039c57086c70ede016c34c80c30eea07e42c485bd004e2b2c46b88d5102a47740658633154e1b042f984b901421b6c116875d156a29cc2a883ab25160fe439e8735074a20ac2e940a18e8e2b640508ab50e6202d2050c72f0aa20282065cacb0eea1c843018a970ff2175455a405b8d9607e406c805b068a4a2c53940c381ce00bc57040a1a61a29ca02bcacb113e2b0201fc4bd09ce210a007c00f00ae006a007c201025a006c4448a89034a1d9401f802b0e3e069c000800f03e2092ca20403f8bc21f743a5803e80af000c10082e700b24ce42f0841707a21f743d889ab13ba1d4201fc16b07a20492000c03f00ae00dc092801b0156)) (q (ReplayFast.packedGroup 5 0x19420f80aa8027002c00080090082003c002838907be105c054801309a23662009c16d0341004600780050002002c0e2803709d2010c399838906fa0e040c68207003e0f7c360850d10ee0cec86b81a9082a4e042a380eb0aba157c3ed832706561e1caec8664801f0004007800a800b00040058005001f185c0be80090122010a002c001000a13a402085610d021b84047400d808e057421885dd0bce337a002c0010012081c00080090086002c0028131067500160008009008606342b080370076557436095bb0d021054297832b04c5000600980430082002c09680010c2e05f4b50887d033a0134ac5813d2a124e7c00292f702be00f400681c321c100160098043001604b40008617034a542402696a1027a0d9c0ce87cf1112519c30e861f0bc219d420d804f0022001400a843109aa15cc3ee800e802b002c00980430bc2000430f96a128ce185c444819d009a0d9c09e9509000a0844020818b015e14a4023400f8026010c00086170c3a002cb5085e10c3e519c09681a50f9e19d420d804f002205f4ac58aa2800b13bc2b9871d04961ec4a0c40018026010c00588890026010c005812d269600540008eb5037e3fca000c0150026010c02080170066184c00c8001001e106c18c8973001604b4aa3860f03a600144de89b10932106c18c895d008200840df84d3211e41c40b7827b22621e640ae858f0ac6179400e908a80432574020810300423b82000c0130086178420d800b025a551c3098015001e0c543b281a5005600041f69440804305bc4de849708360c6476980411362074c13d80052c621e640ae858f0ac617942f18edd003b139c60840198026010c0858040802f00540098043082e02a43344015802a0f3c00b801300864bdc005812d2a7e010444481a5013e00b40ea80450212184c30780ab073a0a0c22380bb09e2326c24b86e3001a063c1e280a522de00e426989732b35005e009804325ee002c096953f0bc2010400a83cf079a54240d280a7013e00b430980ab002e4bb4890835704be1b7419b81cb051656242724017a2e60fa499d82e10a9500560098043034d004e001800b025a12143a387f90b7a435c0d4873327d2053c1c38621010a21dc00a80132d1e01d410d8596802b0104014829b0065004e005800303521d1c3fc83870b7a56b409693e90c4214fc1d3855d21ae121439988770a1e053c0e28013134e4f5420a8263003d004e0e2811f2242007c05f962c8017002c009861d0c2e005c00c803700861ccc3a3801d002a12d444940158016004c00b8019006e00740218747089a185c30e861f0422008400a83eb03ee5c649b384b518e2) (q (ReplayFast.packedGroup 4 0x143ba801507d20f1c00982df05d6031c42e86e300321d5c3a587dd0786014c04d80aa8033003c000804113ee06cc7a581cf1fd5004e00080170012000c0208011001a004a00bc00f00c5005600283df0eea003c00080410012025c20d80ab00020024001804100221b7400680130d861e32009c00f0002010403b80f48023003c00280010016004402080090006183c3098015015612f400980970836105c1e383c913f21b743ba86bd07d21cc41c0801709de0b243a2871c802f1e04381876b0aea0cc2009c011000200240558613000a147c00b86c105ae1d0c0098124802f00540088001001202ac28d80b90c26001400583e907ca51a41c4837d070205240a5877509de1c7404a84510e96106c45c832701ca009200ac00b000a000400880090c26003c00a83e907ca0df400b946927ae278c20d88b9032200040048003001e01040c08215069231b407a401780160014ba88001001e004400a83e50eea04ec1f483890012183c258861300060104264809712720f2400b868f003213c401f83910f0201e410a83ad099a14ec4b78ca32b35006600080110156002200bc011001e01040008097083600240028015002e0f9200ac01100020024020800f0d82005404b841b082e005e45f80aa802b001400080110012184c16b86c10026) (ReplayFast.packedGroup 2 0xe006c0008005001e0044005955d01be000c020803700860e8c63840038022002caae8001001e07140048003001a03d40d981bf1d5d002e00780010016184c10380088017003c00080170082025c20b8017001e00040058041012e106c00489390022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34958 : (runProg 6 (evenMask 217) (s34958,get4 s34958 0) p34958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h75 h78 h91 h96 h109 h112 h114 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s34958 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R Z7212 u75 75),(R u1 Z4 1)⟩,⟨Z747,(R (R Z4729 u126 126) u127 127),Z747,Z747⟩,⟨Z1564,(R (R Z5413 u120 120) u126 126),Z1564,Z1564⟩,⟨(R Z2423 u48 48),Z6370,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u68 Z169 68),Z3756,(R Z7434 u30 30),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R Z4821 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5681 u109 109) u114 114),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4007 u78 78),(R Z7766 u30 30),(R u4 Z341 4)⟩,⟨Z1135,(R (R Z4960 u91 91) u114 114),Z1135,Z1135⟩,⟨Z1998,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1998,Z1998⟩,⟨(R u57 Z2929 57),Z6836,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4355 u91 91) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1326,(R (R Z5192 u126 126) u127 127),Z1326,Z1326⟩,⟨(R Z2185 u110 110),Z6162,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3237,Z7034,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7260 u75 75),(R u65 Z22 65)⟩,⟨(R u112 Z791 112),(R Z4756 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 Z1614 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6450,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3803,Z7462,(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R (R Z4853 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5723 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R Z6738 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4042 u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1165,(R Z5013 u109 109),Z1165,Z1165⟩,⟨Z2024,(R Z5962 u75 75),Z2024,Z2024⟩,⟨(R u121 Z2945 121),Z6898,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,(R Z4506 u126 126),Z639,Z639⟩,⟨Z1358,(R Z5256 u126 126),Z1358,Z1358⟩,⟨Z2236,(R Z6214 u75 75),Z2236,Z2236⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3637,Z7301,(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R Z4779 u78 78),Z888,Z888⟩,⟨Z1712,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1712,Z1712⟩,⟨Z2613,Z6498,Z2613,Z2613⟩⟩,⟨⟨Z264,Z3866,Z7586,Z264⟩,⟨Z1076,(R (R Z4874 u78 78) u126 126),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z5759 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6766,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z462,Z4171,Z462,Z462⟩,⟨Z1189,(R (R Z5053 u120 120) u127 127),Z1189,Z1189⟩,⟨Z2060,Z6018,Z2060,Z2060⟩,⟨(R u57 Z3014 57),(R Z6922 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4613 u126 126),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1470 u30 30),(R (R Z5301 u114 114) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 Z2278 124),Z6258,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3420,(R Z7129 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3694,Z7385,(R u4 Z152 4)⟩,⟨Z942,(R (R Z4799 u78 78) u91 91),Z942,Z942⟩,⟨Z1770,(R (R Z5576 u114 114) u127 127),Z1770,Z1770⟩,⟨Z2667,Z6574,Z2667,Z2667⟩⟩,⟨⟨Z315,Z3954,Z7657,Z315⟩,⟨Z1117,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1117,Z1117⟩,⟨Z1966,(R (R Z5795 u109 109) u127 127),Z1966,Z1966⟩,⟨Z2871,Z6788,Z2871,Z2871⟩⟩,⟨⟨Z515,(R Z4254 u91 91),Z515,Z515⟩,⟨(R u57 Z1239 57),(R Z5146 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u109 109),Z6074,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 Z3094 124),Z6973,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z719,(R (R Z4679 u114 114) u120 120),Z719,Z719⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5371 u126 126),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2365 46),(R Z6312 u30 30),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3475,(R (R Z7178 u30 30) u75 75),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7229 u75 75),(R u1 Z8 1)⟩,⟨(R Z754 u75 75),(R Z4734 u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1570,(R (R Z5429 u91 91) u126 126),Z1570,Z1570⟩,⟨Z2445,Z6390,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z173 68),Z3776,(R Z7444 u30 30),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z4838 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R Z5696 u114 114) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z6715,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4015 u78 78),Z7794,(R u4 Z351 4)⟩,⟨Z1150,(R Z4978 u127 127),Z1150,Z1150⟩,⟨Z2004,(R (R Z5856 u114 114) u127 127),Z2004,Z2004⟩,⟨(R u121 Z2933 121),(R Z6843 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z595 u75 75),(R (R Z4364 u91 91) u126 126),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨Z1331,(R Z5208 u91 91),Z1331,Z1331⟩,⟨Z2189,(R Z6176 u75 75),Z2189,Z2189⟩,⟨Z3327,(R (R Z7043 u30 30) u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7275 u75 75),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4762 u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5480 u91 91) u127 127),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6456 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,Z3827,Z7474,Z225⟩,⟨(R u53 Z1038 53),(R (R Z4858 u78 78) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6743,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4048 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1174,(R Z5025 u120 120),Z1174,Z1174⟩,⟨Z2028,Z5972,Z2028,Z2028⟩,⟨(R u57 Z2953 57),(R Z6905 u75 75),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4540 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1394,(R Z5275 u126 126),Z1394,Z1394⟩,⟨(R Z2240 u75 75),Z6234,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7323,Z88⟩,⟨Z911,(R (R Z4784 u78 78) u91 91),Z911,Z911⟩,⟨Z1735,(R Z5534 u109 109),Z1735,Z1735⟩,⟨Z2639,Z6514,Z2639,Z2639⟩⟩,⟨⟨Z277,Z3875,Z7634,Z277⟩,⟨Z1099,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1099,Z1099⟩,⟨Z1924,(R (R Z5766 u109 109) u126 126),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6770,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z476,(R Z4182 u126 126),Z476,Z476⟩,⟨(R u32 Z1197 32),(R Z5065 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2071 112),(R Z6036 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3039 121),Z6929,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z707,(R Z4629 u109 109),Z707,Z707⟩,⟨Z1475,(R Z5306 u127 127),Z1475,Z1475⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6270,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3427,(R Z7135 u30 30),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,Z7400,(R u4 Z156 4)⟩,⟨(R Z964 u91 91),(R (R Z4804 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,(R (R Z5586 u126 126) u127 127),Z1787,Z1787⟩,⟨Z2673,Z6602,Z2673,Z2673⟩⟩,⟨⟨Z322,(R Z3971 u127 127),(R Z7691 u30 30),Z322⟩,⟨Z1121,(R Z4919 u126 126),Z1121,Z1121⟩,⟨Z1973,(R Z5809 u126 126),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z6796 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4306 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),(R Z5163 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2147 46),Z6094,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 Z3098 124),Z6983,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z723,(R (R Z4690 u114 114) u127 127),Z723,Z723⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5386 u120 120),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R (R u46 Z2374 46) u48 48),Z6322,(R (R u46 Z2374 46) u48 48),(R (R u46 Z2374 46) u48 48)⟩,⟨Z3493,(R Z7185 u75 75),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7243 u75 75),(R u1 Z13 1)⟩,⟨Z758,(R (R Z4743 u78 78) u109 109),Z758,Z758⟩,⟨Z1593,(R (R Z5452 u91 91) u126 126),Z1593,Z1593⟩,⟨(R u112 Z2487 112),(R Z6410 u30 30),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R Z7450 u30 30),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),(R (R Z4843 u78 78) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5708,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z6721 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4025 u78 78) u114 114),Z7818,(R u68 Z365 68)⟩,⟨Z1155,(R Z5000 u126 126),Z1155,Z1155⟩,⟨Z2010,(R (R Z5864 u120 120) u126 126),Z2010,Z2010⟩,⟨(R u121 Z2937 121),Z6853,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z605,(R Z4414 u126 126),Z605,Z605⟩,⟨Z1337,(R (R Z5216 u91 91) u114 114),Z1337,Z1337⟩,⟨Z2207,(R Z6190 u75 75),Z2207,Z2207⟩,⟨Z3341,Z7053,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7293,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z4769 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1680,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6462,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z248,Z3832,Z7514,Z248⟩,⟨(R u117 Z1056 117),(R Z4863 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z5746 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6749 u75 75),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4113 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1178,(R (R Z5032 u109 109) u120 120),Z1178,Z1178⟩,⟨Z2036,Z5982,Z2036,Z2036⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6910 u75 75),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z654,(R Z4574 u120 120),Z654,Z654⟩,⟨(R u32 Z1405 32),(R Z5283 u126 126),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u60 60),Z6242,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3652,Z7344,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z916 u114 114),(R Z4789 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1749,(R Z5551 u109 109),Z1749,Z1749⟩,⟨Z2649,(R Z6542 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z289,Z3880,(R Z7644 u30 30),Z289⟩,⟨Z1104,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1104,Z1104⟩,⟨Z1937,(R Z5782 u127 127),Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z6779,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z490,Z4214,Z490,Z490⟩,⟨Z1209,(R Z5086 u126 126),Z1209,Z1209⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3086 124),(R Z6936 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z711,(R (R Z4642 u109 109) u126 126),Z711,Z711⟩,⟨Z1485,(R Z5318 u91 91),Z1485,Z1485⟩,⟨Z2310,Z6282,Z2310,Z2310⟩,⟨Z3451,Z7150,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R Z7413 u30 30),(R u68 Z161 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1796,(R Z5664 u109 109),Z1796,Z1796⟩,⟨(R Z2691 u60 60),Z6622,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z329,(R Z3982 u78 78),Z7720,Z329⟩,⟨Z1125,(R Z4931 u114 114),Z1125,Z1125⟩,⟨Z1977,(R (R Z5816 u126 126) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2916 57),(R Z6819 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4322 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1288,(R (R Z5168 u109 109) u120 120),Z1288,Z1288⟩,⟨Z2166,Z6122,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6996 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z733,(R Z4704 u126 126),Z733,Z733⟩,⟨(R u32 Z1556 32),(R Z5392 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2414,Z6332,Z2414,Z2414⟩,⟨Z3500,(R Z7191 u75 75),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R (R Z7251 u30 30) u75 75),(R u1 Z17 1)⟩,⟨(R u32 Z766 32),(R (R Z4750 u78 78) u127 127),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5465 u91 91) u109 109),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6426,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3797,Z7455,(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),(R (R Z4848 u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5717 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z6731 u75 75),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4032 u78 78),Z7834,(R u68 Z372 68)⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨Z2018,Z5903,Z2018,Z2018⟩,⟨(R u121 Z2941 121),(R Z6884 u75 75),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,(R Z4483 u109 109),Z618,Z618⟩,⟨Z1343,(R (R Z5221 u91 91) u127 127),Z1343,Z1343⟩,⟨Z2220,(R Z6200 u75 75),Z2220,Z2220⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R Z7297 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨Z879,(R Z4774 u78 78),Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R (R Z5497 u91 91) u114 114) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6481,Z2581,Z2581⟩⟩,⟨⟨Z253,Z3840,(R Z7568 u30 30),Z253⟩,⟨(R u117 Z1064 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z5753 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6758 u75 75),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z4126,Z440,Z440⟩,⟨Z1182,(R (R Z5046 u114 114) u127 127),Z1182,Z1182⟩,⟨Z2053,Z5998,Z2053,Z2053⟩,⟨(R u57 Z3010 57),(R Z6915 u75 75),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4587 u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5288 u109 109) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2271 124),Z6250,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3413,Z7115,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3689,(R Z7357 u30 30),(R u4 Z144 4)⟩,⟨Z935,(R Z4794 u78 78),Z935,Z935⟩,⟨(R Z1763 u114 114),(R (R Z5562 u109 109) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2661,(R Z6558 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z302,Z3884,(R Z7649 u30 30),Z302⟩,⟨Z1113,(R (R Z4896 u78 78) u126 126),Z1113,Z1113⟩,⟨Z1954,(R (R Z5790 u109 109) u114 114),Z1954,Z1954⟩,⟨(R u117 Z2844 117),(R Z6783 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z503,(R Z4246 u126 126),Z503,Z503⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5113 u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z6058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6941,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z715,(R (R Z4647 u109 109) u127 127),Z715,Z715⟩,⟨Z1497,(R Z5339 u127 127),Z1497,Z1497⟩,⟨(R u46 Z2355 46),Z6298,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3469,(R Z7173 u75 75),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,Z7425,(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z4816 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5675,Z1805,Z1805⟩,⟨(R u53 Z2721 53),Z6646,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,(R (R Z3991 u78 78) u91 91),(R Z7749 u30 30),Z334⟩,⟨Z1129,(R Z4951 u127 127),Z1129,Z1129⟩,⟨Z1984,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1984,Z1984⟩,⟨(R u57 Z2921 57),Z6824,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4345 u91 91) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,(R Z5185 u126 126),Z1316,Z1316⟩,⟨Z2178,Z6142,Z2178,Z2178⟩,⟨(R Z3232 u64 64),Z7006,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z740,(R (R Z4714 u120 120) u126 126),Z740,Z740⟩,⟨(R u32 Z1560 32),(R (R Z5406 u114 114) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨Z3506,(R Z7196 u75 75),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R Z7220 u75 75),(R u1 Z5 1)⟩,⟨Z751,(R (R Z4730 u126 126) u127 127),Z751,Z751⟩,⟨Z1566,(R (R Z5414 u120 120) u127 127),Z1566,Z1566⟩,⟨(R u112 Z2432 112),Z6374,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u68 Z170 68),Z3757,Z7435,(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R (R Z4822 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5683 u109 109) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4008 u78 78),Z7779,(R u4 Z345 4)⟩,⟨Z1136,(R (R Z4964 u91 91) u126 126),Z1136,Z1136⟩,⟨Z2001,(R (R (R Z5834 u109 109) u120 120) u127 127),Z2001,Z2001⟩,⟨(R u121 Z2930 121),(R Z6839 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4361 u91 91) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1328,(R Z5202 u114 114),Z1328,Z1328⟩,⟨Z2186,(R Z6170 u75 75),Z2186,Z2186⟩,⟨Z3317,(R Z7037 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7262 u75 75),(R u65 Z24 65)⟩,⟨(R u112 Z793 112),(R Z4758 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u32 Z1623 32),(R Z5476 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2507,(R Z6453 u30 30),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z214 65),Z3806,Z7463,(R u65 Z214 65)⟩,⟨(R u53 Z1030 53),(R Z4854 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1853 68),(R Z5724 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6739,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,(R (R Z4043 u78 78) u126 126),Z384,Z384⟩,⟨Z1167,(R Z5019 u126 126),Z1167,Z1167⟩,⟨Z2025,Z5966,Z2025,Z2025⟩,⟨Z2946,(R Z6901 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R Z646 u78 78),Z4520,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1363,(R Z5260 u109 109),Z1363,Z1363⟩,⟨(R Z2237 u75 75),(R Z6222 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3375,(R Z7072 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3639,Z7302,(R u68 (R u65 Z63 65) 68)⟩,⟨Z890,(R (R Z4780 u78 78) u120 120),Z890,Z890⟩,⟨Z1723,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1723,Z1723⟩,⟨Z2623,Z6502,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3868,(R Z7588 u30 30),Z270⟩,⟨Z1088,(R (R Z4875 u78 78) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5760 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),Z6767,(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩⟩,⟨⟨Z464,(R Z4174 u120 120),Z464,Z464⟩,⟨(R u32 Z1190 32),(R (R Z5056 u126 126) u127 127),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2061 112),Z6022,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3015 57),Z6923,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4616 u126 126),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1471 u30 30),(R (R Z5302 u114 114) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2279 112),Z6260,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3422,(R Z7131 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,Z7389,(R u4 Z153 4)⟩,⟨Z947,(R (R Z4801 u78 78) u91 91),Z947,Z947⟩,⟨Z1773,(R Z5579 u126 126),Z1773,Z1773⟩,⟨Z2669,Z6582,Z2669,Z2669⟩⟩,⟨⟨Z316,(R Z3958 u120 120),Z7661,Z316⟩,⟨Z1118,Z4907,Z1118,Z1118⟩,⟨Z1969,(R Z5802 u114 114),Z1969,Z1969⟩,⟨Z2878,Z6790,Z2878,Z2878⟩⟩,⟨⟨Z517,(R Z4282 u109 109),Z517,Z517⟩,⟨(R u57 Z1242 57),(R Z5156 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6976,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z720,(R (R Z4685 u114 114) u126 126),Z720,Z720⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5372 u127 127),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u46 Z2366 46),Z6314,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3488,(R Z7179 u75 75),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R Z7235 u75 75),(R u1 Z10 1)⟩,⟨Z755,(R (R Z4736 u78 78) u91 91),Z755,Z755⟩,⟨Z1571,(R (R Z5430 u91 91) u127 127),Z1571,Z1571⟩,⟨(R (R Z2453 u109 109) u127 127),Z6394,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨(R u68 Z174 68),Z3778,(R Z7446 u30 30),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),(R Z4839 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5700 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6716,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4016 u78 78),Z7805,(R u4 Z352 4)⟩,⟨Z1151,Z4992,Z1151,Z1151⟩,⟨Z2007,(R (R (R Z5858 u114 114) u120 120) u126 126),Z2007,Z2007⟩,⟨(R u121 Z2934 121),(R Z6845 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R (R Z4368 u91 91) u127 127),Z599,Z599⟩,⟨Z1334,(R Z5212 u91 91),Z1334,Z1334⟩,⟨Z2194,(R Z6178 u75 75),Z2194,Z2194⟩,⟨Z3331,(R Z7044 u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7280 u75 75),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z4764 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5482 u91 91) u109 109) u114 114),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6457,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z228,Z3828,Z7486,Z228⟩,⟨(R u53 Z1041 53),(R Z4859 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R Z5730 u109 109) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z6745,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4089 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,(R Z5027 u126 126),Z1175,Z1175⟩,⟨Z2029,Z5974,Z2029,Z2029⟩,⟨(R u57 Z2954 57),(R Z6906 u75 75),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4545 u126 126),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1395 32),(R Z5276 u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2241 u75 75),Z6236,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3645,(R Z7333 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z913 u114 114),(R Z4785 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1736,(R Z5540 u126 126),Z1736,Z1736⟩,⟨Z2645,Z6522,Z2645,Z2645⟩⟩,⟨⟨(R Z279 u78 78),Z3876,Z7638,(R Z279 u78 78)⟩,⟨(R Z1100 u30 30),(R (R (R Z4881 u78 78) u109 109) u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u46 Z1926 46),(R (R Z5767 u109 109) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2810 53),Z6773,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z482,(R Z4187 u127 127),Z482,Z482⟩,⟨(R u32 Z1200 32),(R Z5071 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2079 u120 120),Z6038,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6930,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z708,(R (R Z4634 u109 109) u120 120),Z708,Z708⟩,⟨Z1476,(R (R Z5308 u120 120) u126 126),Z1476,Z1476⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6272,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3428,Z7139,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,(R Z7401 u30 30),(R u4 Z157 4)⟩,⟨Z966,(R (R (R Z4805 u78 78) u91 91) u109 109),Z966,Z966⟩,⟨Z1788,(R Z5655 u109 109),Z1788,Z1788⟩,⟨Z2678,Z6606,Z2678,Z2678⟩⟩,⟨⟨Z323,(R Z3973 u78 78),(R Z7694 u30 30),Z323⟩,⟨Z1122,(R Z4920 u127 127),Z1122,Z1122⟩,⟨(R Z1974 u110 110),(R Z5810 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2884 u64 64),Z6798,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4308 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R Z5164 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2149 46),(R Z6102 u75 75),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 Z3102 124),Z6989,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z724,(R (R Z4692 u114 114) u127 127),Z724,Z724⟩,⟨Z1553,(R Z5388 u126 126),Z1553,Z1553⟩,⟨Z2401,Z6326,Z2401,Z2401⟩,⟨Z3495,(R Z7186 u75 75),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7245 u75 75),(R u1 Z14 1)⟩,⟨Z760,(R (R Z4745 u78 78) u114 114),Z760,Z760⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5455 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6414,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R Z7451 u30 30),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),(R Z4844 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5709 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z6722,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4027 u78 78) u114 114),Z7821,(R u68 Z366 68)⟩,⟨Z1156,(R Z5001 u127 127),Z1156,Z1156⟩,⟨Z2012,(R (R Z5865 u120 120) u127 127),Z2012,Z2012⟩,⟨(R u121 Z2938 121),Z6860,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z607,(R Z4416 u126 126),Z607,Z607⟩,⟨Z1338,(R Z5217 u91 91),Z1338,Z1338⟩,⟨Z2210,(R (R Z6194 u30 30) u75 75),Z2210,Z2210⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7294,(R u65 Z33 65)⟩,⟨Z859,(R Z4770 u78 78),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2575,Z6466,Z2575,Z2575⟩⟩,⟨⟨Z249,Z3833,(R Z7522 u30 30),Z249⟩,⟨(R u117 Z1058 117),(R (R Z4864 u78 78) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R (R Z5748 u120 120) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z6751 u75 75),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4115 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1179,(R (R Z5034 u109 109) u126 126),Z1179,Z1179⟩,⟨Z2040,Z5986,Z2040,Z2040⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6911 u75 75),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4581 u126 126),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1418 u60 60),(R Z5284 u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6244,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3388,(R Z7108 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,Z7350,(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,(R Z4790 u78 78),Z917,Z917⟩,⟨Z1760,(R Z5557 u126 126),Z1760,Z1760⟩,⟨Z2658,(R Z6546 u30 30),Z2658,Z2658⟩⟩,⟨⟨Z290,Z3881,(R Z7645 u30 30),Z290⟩,⟨Z1107,(R (R (R Z4892 u78 78) u114 114) u126 126),Z1107,Z1107⟩,⟨(R u46 Z1939 46),(R (R Z5784 u120 120) u126 126),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2820 53),Z6780,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4238 u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1211,(R (R Z5094 u91 91) u109 109),Z1211,Z1211⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3087 124),Z6937,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z712,(R (R Z4644 u109 109) u126 126),Z712,Z712⟩,⟨Z1487,(R (R Z5319 u91 91) u109 109),Z1487,Z1487⟩,⟨Z2321,Z6284,Z2321,Z2321⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,Z7414,(R u68 Z162 68)⟩,⟨Z970,(R (R (R Z4811 u78 78) u91 91) u126 126),Z970,Z970⟩,⟨Z1797,(R Z5670 u126 126),Z1797,Z1797⟩,⟨(R u124 Z2700 124),Z6630,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z330,(R Z3987 u78 78),Z7724,Z330⟩,⟨Z1126,(R Z4935 u126 126),Z1126,Z1126⟩,⟨Z1979,(R (R Z5823 u109 109) u114 114),Z1979,Z1979⟩,⟨(R u57 Z2917 57),Z6820,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4330 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1302,(R (R Z5170 u109 109) u126 126),Z1302,Z1302⟩,⟨Z2171,(R Z6130 u30 30),Z2171,Z2171⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6998 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z734,(R Z4706 u127 127),Z734,Z734⟩,⟨(R u32 Z1557 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z6338,Z2415,Z2415⟩,⟨Z3501,(R (R Z7192 u30 30) u75 75),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R (R Z7252 u30 30) u75 75),(R u1 Z18 1)⟩,⟨(R u32 Z770 32),(R Z4752 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5469 u91 91) u120 120),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u112 Z2498 112),Z6430,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3799,Z7456,(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),(R Z4849 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5719 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6732,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4033 u78 78) u120 120),Z7835,(R u68 Z373 68)⟩,⟨Z1161,(R Z5010 u126 126),Z1161,Z1161⟩,⟨Z2021,Z5923,Z2021,Z2021⟩,⟨(R u121 Z2942 121),Z6885,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R Z4484 u109 109),Z619,Z619⟩,⟨Z1346,(R Z5233 u126 126),Z1346,Z1346⟩,⟨Z2223,(R Z6202 u75 75),Z2223,Z2223⟩,⟨Z3357,Z7062,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3621,Z7298,(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R Z4775 u78 78),Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6482,Z2582,Z2582⟩⟩,⟨⟨Z254,Z3841,Z7575,Z254⟩,⟨(R u117 Z1065 117),(R (R Z4870 u78 78) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),(R Z5755 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R Z6759 u75 75),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z452,(R Z4130 u91 91),Z452,Z452⟩,⟨(R u32 Z1184 32),(R Z5049 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2054 u48 48),Z6002,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z3011 57),Z6917,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,(R Z4592 u109 109),Z663,Z663⟩,⟨Z1447,(R (R Z5290 u109 109) u126 126),Z1447,Z1447⟩,⟨(R u112 Z2273 112),Z6252,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3415,(R Z7118 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3690,(R Z7359 u30 30),(R u4 Z145 4)⟩,⟨Z938,(R (R Z4795 u78 78) u120 120),Z938,Z938⟩,⟨(R Z1764 u114 114),(R (R Z5564 u109 109) u126 126),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2663,(R Z6562 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z303,Z3885,(R Z7650 u30 30),Z303⟩,⟨Z1114,(R (R Z4897 u78 78) u127 127),Z1114,Z1114⟩,⟨Z1957,(R Z5791 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z6784,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z505,(R Z4247 u126 126),Z505,Z505⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5134 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6062 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6943,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z716,(R (R Z4648 u109 109) u127 127),Z716,Z716⟩,⟨Z1498,(R Z5355 u109 109),Z1498,Z1498⟩,⟨(R u46 Z2356 46),Z6302,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3470,(R Z7175 u75 75),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7428,(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R Z4817 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z5676 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6654,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3992 u78 78) u91 91),(R Z7751 u30 30),(R u4 Z335 4)⟩,⟨Z1130,(R Z4952 u91 91),Z1130,Z1130⟩,⟨Z1986,(R (R Z5828 u109 109) u120 120),Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z6826,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4346 u91 91) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1317,(R Z5186 u127 127),Z1317,Z1317⟩,⟨Z2182,Z6146,Z2182,Z2182⟩,⟨(R Z3233 u64 64),Z7007,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z741,(R (R Z4716 u120 120) u126 126),Z741,Z741⟩,⟨(R u32 Z1561 32),(R (R Z5407 u114 114) u127 127),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2419,Z6358,Z2419,Z2419⟩,⟨Z3527,(R Z7197 u75 75),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3538,(R Z7224 u75 75),(R u1 Z6 1)⟩,⟨(R Z752 u75 75),(R (R Z4731 u126 126) u127 127),(R Z752 u75 75),(R Z752 u75 75)⟩,⟨Z1568,(R (R Z5417 u126 126) u127 127),Z1568,Z1568⟩,⟨(R u112 Z2434 112),Z6378,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3763,Z7439,(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R (R Z4824 u78 78) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5685 u109 109) u126 126),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z6702,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4012 u78 78),Z7784,(R u4 Z346 4)⟩,⟨Z1137,(R (R Z4965 u91 91) u127 127),Z1137,Z1137⟩,⟨Z2002,(R (R (R Z5837 u109 109) u126 126) u127 127),Z2002,Z2002⟩,⟨(R u121 Z2931 121),(R Z6841 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4362 u91 91) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1329,(R Z5206 u126 126),Z1329,Z1329⟩,⟨(R Z2187 u110 110),(R Z6172 u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,(R Z7038 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7263 u75 75),(R u65 Z25 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4759 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5477 u91 91) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3823,Z7468,(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),(R (R Z4855 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R Z5726 u109 109) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6740,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,(R (R Z4044 u78 78) u126 126),Z387,Z387⟩,⟨Z1169,(R Z5021 u109 109),Z1169,Z1169⟩,⟨Z2026,Z5968,Z2026,Z2026⟩,⟨(R u57 Z2951 57),(R Z6902 u75 75),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4524 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1364,(R Z5266 u126 126),Z1364,Z1364⟩,⟨(R Z2238 u75 75),(R Z6224 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3376,Z7073,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,Z7304,(R u68 (R u65 Z64 65) 68)⟩,⟨Z895,(R (R Z4782 u78 78) u126 126),Z895,Z895⟩,⟨Z1729,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1729,Z1729⟩,⟨Z2634,Z6506,Z2634,Z2634⟩⟩,⟨⟨(R Z275 u78 78),Z3873,(R Z7594 u30 30),(R Z275 u78 78)⟩,⟨(R Z1097 u30 30),(R (R (R Z4877 u78 78) u109 109) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1913 117),(R (R Z5762 u109 109) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),Z6768,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z466,(R Z4175 u120 120),Z466,Z466⟩,⟨(R u32 Z1191 32),(R Z5058 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2065 112),Z6030,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6925,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z705,(R (R Z4625 u109 109) u114 114),Z705,Z705⟩,⟨Z1473,(R Z5303 u120 120),Z1473,Z1473⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6262,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3424,(R Z7132 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7395,(R u4 Z154 4)⟩,⟨Z950,(R (R Z4802 u78 78) u91 91),Z950,Z950⟩,⟨Z1776,(R (R Z5582 u120 120) u126 126),Z1776,Z1776⟩,⟨Z2670,Z6592,Z2670,Z2670⟩⟩,⟨⟨Z317,(R Z3959 u120 120),Z7675,Z317⟩,⟨Z1119,Z4912,Z1119,Z1119⟩,⟨(R Z1971 u110 110),(R (R Z5805 u114 114) u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2880 u64 64),Z6791,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z518,(R Z4290 u114 114),Z518,Z518⟩,⟨(R u57 Z1248 57),(R Z5157 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2143 46),Z6082,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6979,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z721,(R (R Z4686 u114 114) u126 126),Z721,Z721⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5380 u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u46 Z2367 46),Z6316,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3489,(R Z7181 u75 75),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7238 u30 30) u75 75),(R u1 Z11 1)⟩,⟨(R Z756 u75 75),(R Z4740 u78 78),(R Z756 u75 75),(R Z756 u75 75)⟩,⟨Z1572,(R Z5445 u91 91),Z1572,Z1572⟩,⟨(R u112 Z2485 112),Z6402,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z175,Z3780,(R Z7447 u30 30),Z175⟩,⟨(R u68 Z1004 68),(R Z4840 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5703 u120 120) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6718,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4018 u78 78) u109 109),Z7809,(R u4 Z353 4)⟩,⟨Z1153,Z4993,Z1153,Z1153⟩,⟨Z2008,(R (R (R Z5859 u114 114) u120 120) u127 127),Z2008,Z2008⟩,⟨(R u121 Z2935 121),(R Z6846 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z602,(R Z4406 u120 120),Z602,Z602⟩,⟨Z1335,(R Z5213 u91 91),Z1335,Z1335⟩,⟨Z2196,(R Z6182 u75 75),Z2196,Z2196⟩,⟨Z3337,(R Z7048 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7284 u75 75),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z4766 u78 78) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5483 u91 91) u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6458,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z242,Z3829,(R Z7502 u30 30),Z242⟩,⟨(R u53 Z1043 53),(R (R Z4860 u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),(R (R Z5731 u109 109) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6746,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),(R Z4092 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1176,(R Z5028 u127 127),Z1176,Z1176⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u57 Z2955 57),(R (R Z6907 u30 30) u75 75),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4548 u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1399 32),(R Z5277 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨Z3384,Z7080,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,Z7334,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z914 u114 114),(R Z4787 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1738,(R Z5549 u126 126),Z1738,Z1738⟩,⟨Z2647,Z6526,Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3877,Z7641,(R Z280 u78 78)⟩,⟨(R Z1102 u30 30),(R (R (R Z4882 u78 78) u109 109) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1928,(R (R Z5777 u114 114) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z6774,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4194 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1202 32),(R Z5072 u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6934,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z709,(R (R Z4636 u109 109) u120 120),Z709,Z709⟩,⟨Z1479,(R (R Z5309 u120 120) u127 127),Z1479,Z1479⟩,⟨(R u46 Z2299 46),Z6274,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,Z7140,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7402,(R u4 Z158 4)⟩,⟨(R Z967 u91 91),(R (R (R Z4807 u78 78) u91 91) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,(R Z5661 u126 126),Z1789,Z1789⟩,⟨Z2679,Z6610,Z2679,Z2679⟩⟩,⟨⟨Z327,(R Z3976 u78 78),Z7700,Z327⟩,⟨Z1123,(R Z4922 u91 91),Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R (R Z5812 u120 120) u126 126),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2885 u64 64),Z6809,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4310 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),(R (R Z5166 u109 109) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6992 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z725,(R Z4695 u120 120),Z725,Z725⟩,⟨(R u32 Z1554 32),(R Z5389 u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z6328,Z2412,Z2412⟩,⟨Z3496,(R Z7189 u75 75),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R (R Z7248 u30 30) u75 75),(R u1 Z15 1)⟩,⟨(R u32 Z761 32),(R (R Z4747 u78 78) u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5456 u91 91) u109 109),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u112 Z2489 112),Z6418,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u1 Z188 1),Z3789,Z7453,(R u1 Z188 1)⟩,⟨(R u68 Z1012 68),(R (R Z4845 u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5715 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6725,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4028 u78 78) u114 114),Z7824,(R u68 Z367 68)⟩,⟨Z1157,Z5003,Z1157,Z1157⟩,⟨Z2013,(R (R Z5868 u126 126) u127 127),Z2013,Z2013⟩,⟨(R u121 Z2939 121),Z6871,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z609,Z4474,Z609,Z609⟩,⟨Z1339,(R (R Z5218 u91 91) u120 120),Z1339,Z1339⟩,⟨Z2212,(R (R Z6196 u30 30) u75 75),Z2212,Z2212⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,Z7295,(R u65 Z34 65)⟩,⟨Z864,(R Z4772 u78 78),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5494 u91 91) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6470,Z2576,Z2576⟩⟩,⟨⟨Z250,Z3835,(R Z7528 u30 30),Z250⟩,⟨(R u117 Z1059 117),(R (R Z4866 u78 78) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R (R Z5749 u120 120) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R (R Z6754 u30 30) u75 75),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4116 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1180,(R (R Z5035 u109 109) u127 127),Z1180,Z1180⟩,⟨(R Z2051 u48 48),(R Z5990 u30 30),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2982 121),(R Z6912 u75 75),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z657,(R Z4582 u126 126),Z657,Z657⟩,⟨(R u124 Z1435 124),(R (R Z5286 u109 109) u114 114),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6246,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3390,Z7110,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,(R Z7353 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z922,(R (R Z4791 u78 78) u109 109),Z922,Z922⟩,⟨(R Z1761 u114 114),(R (R Z5560 u109 109) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2659,(R Z6548 u30 30),Z2659,Z2659⟩⟩,⟨⟨Z291,Z3882,(R Z7646 u30 30),Z291⟩,⟨Z1108,(R (R (R Z4893 u78 78) u114 114) u127 127),Z1108,Z1108⟩,⟨(R u46 Z1942 46),(R (R Z5785 u120 120) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2821 53),Z6781,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4239 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z5100 u91 91) u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2097 57),Z6050,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3088 124),Z6939,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z713,(R (R Z4645 u109 109) u127 127),Z713,Z713⟩,⟨Z1495,(R (R Z5325 u91 91) u126 126),Z1495,Z1495⟩,⟨(R u46 Z2353 46),Z6286,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3465,Z7164,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,Z7423,(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5672 u109 109),Z1799,Z1799⟩,⟨(R u124 Z2701 124),Z6634,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z332,(R Z3988 u78 78),(R Z7738 u30 30),Z332⟩,⟨Z1127,(R Z4936 u127 127),Z1127,Z1127⟩,⟨Z1981,(R (R (R Z5824 u109 109) u114 114) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2918 57),Z6821,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4334 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1310 u30 30),(R (R Z5171 u109 109) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2176,Z6134,Z2176,Z2176⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7003,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z735,(R Z4708 u127 127),Z735,Z735⟩,⟨(R u32 Z1558 32),(R (R Z5395 u109 109) u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2416,Z6340,Z2416,Z2416⟩,⟨Z3503,(R Z7193 u75 75),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R Z7254 u30 30) u75 75),(R u65 Z20 65)⟩,⟨(R u32 Z772 32),(R (R Z4753 u78 78) u91 91),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1611 32),(R (R Z5471 u91 91) u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6438,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3800,Z7458,(R u65 Z208 65)⟩,⟨Z1018,(R Z4850 u78 78),Z1018,Z1018⟩,⟨Z1839,Z5720,Z1839,Z1839⟩,⟨(R u117 Z2744 117),Z6733,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4036 u78 78) u120 120),Z7840,(R u68 Z377 68)⟩,⟨Z1163,(R Z5011 u127 127),Z1163,Z1163⟩,⟨Z2022,Z5954,Z2022,Z2022⟩,⟨(R u121 Z2943 121),Z6886,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z621,(R Z4498 u120 120),Z621,Z621⟩,⟨Z1347,(R Z5234 u127 127),Z1347,Z1347⟩,⟨Z2226,(R Z6206 u75 75),Z2226,Z2226⟩,⟨Z3359,Z7065,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,Z7299,(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R (R Z4776 u78 78) u109 109),Z885,Z885⟩,⟨(R u65 Z1703 65),(R (R Z5501 u91 91) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2583,Z6486,Z2583,Z2583⟩⟩,⟨⟨Z257,Z3854,Z7576,Z257⟩,⟨(R u117 Z1067 117),(R Z4871 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z5756,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R Z6761 u75 75),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z459,(R Z4160 u109 109),Z459,Z459⟩,⟨Z1186,(R Z5050 u127 127),Z1186,Z1186⟩,⟨(R Z2056 u48 48),Z6006,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3012 57),Z6920,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4606 u120 120),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1464,(R (R Z5291 u109 109) u127 127),Z1464,Z1464⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6254 u30 30),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3691,Z7365,(R u4 Z150 4)⟩,⟨Z940,(R (R Z4797 u78 78) u126 126),Z940,Z940⟩,⟨Z1765,(R (R Z5565 u109 109) u127 127),Z1765,Z1765⟩,⟨Z2665,(R Z6564 u30 30),Z2665,Z2665⟩⟩,⟨⟨Z304,Z3886,Z7654,Z304⟩,⟨Z1115,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1115,Z1115⟩,⟨Z1962,(R (R Z5792 u109 109) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2848 117),Z6786,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z512,(R Z4250 u127 127),Z512,Z512⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5136 u126 126),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6066,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3092 124),Z6944,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z717,(R Z4676 u114 114),Z717,Z717⟩,⟨Z1499,(R Z5361 u126 126),Z1499,Z1499⟩,⟨(R u46 Z2357 46),Z6306,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3471,(R Z7176 u75 75),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7429,(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R (R Z4818 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5678 u126 126),Z1813,Z1813⟩,⟨(R u53 Z2723 53),Z6662,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3996 u78 78),(R Z7756 u30 30),(R u4 Z339 4)⟩,⟨Z1132,(R Z4957 u91 91),Z1132,Z1132⟩,⟨Z1992,(R (R Z5830 u109 109) u126 126),Z1992,Z1992⟩,⟨(R u57 Z2927 57),Z6827,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4350 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1320,(R (R Z5188 u120 120) u126 126),Z1320,Z1320⟩,⟨(R Z2183 u110 110),Z6150,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3234 u64 64),Z7024,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z745,(R (R Z4719 u120 120) u127 127),Z745,Z745⟩,⟨(R u32 Z1562 32),(R Z5410 u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2420,(R Z6362 u30 30),Z2420,Z2420⟩,⟨Z3528,(R Z7199 u75 75),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3539,(R (R Z7228 u30 30) u75 75),(R u1 Z7 1)⟩,⟨(R Z753 u75 75),(R (R Z4732 u126 126) u127 127),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨Z1569,(R (R Z5423 u91 91) u109 109),Z1569,Z1569⟩,⟨(R u112 Z2436 112),Z6382,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3775,Z7441,(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R (R Z4825 u78 78) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R Z5686 u109 109) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6713,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4013 u78 78),Z7788,(R u4 Z347 4)⟩,⟨Z1139,(R Z4977 u126 126),Z1139,Z1139⟩,⟨Z2003,(R (R Z5855 u114 114) u126 126),Z2003,Z2003⟩,⟨(R u121 Z2932 121),(R Z6842 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4363 u91 91) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1330,(R Z5207 u127 127),Z1330,Z1330⟩,⟨(R Z2188 u110 110),(R Z6174 u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3325,(R Z7042 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7269 u75 75),(R u65 Z26 65)⟩,⟨Z811,(R (R Z4760 u78 78) u109 109),Z811,Z811⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5479 u91 91) u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6455 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3826,Z7469,(R u65 Z219 65)⟩,⟨(R u53 Z1033 53),(R (R Z4857 u78 78) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),(R Z5727 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z6742,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1172,(R Z5023 u114 114),Z1172,Z1172⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨(R u57 Z2952 57),(R Z6904 u75 75),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4539 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1367,(R Z5269 u109 109),Z1367,Z1367⟩,⟨(R Z2239 u75 75),(R Z6226 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,Z7305,(R u68 (R u65 Z65 65) 68)⟩,⟨Z901,(R (R Z4783 u78 78) u127 127),Z901,Z901⟩,⟨Z1734,(R Z5530 u126 126),Z1734,Z1734⟩,⟨Z2635,Z6510,Z2635,Z2635⟩⟩,⟨⟨(R Z276 u78 78),Z3874,(R Z7633 u30 30),(R Z276 u78 78)⟩,⟨(R Z1098 u30 30),(R (R Z4878 u78 78) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1919 u109 109),(R (R Z5764 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),(R Z6769 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z470,(R Z4181 u126 126),Z470,Z470⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨(R u112 Z2067 112),(R Z6034 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6926,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z706,(R (R Z4627 u109 109) u114 114),Z706,Z706⟩,⟨Z1474,(R Z5305 u126 126),Z1474,Z1474⟩,⟨(R u124 Z2284 124),Z6266,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3425,(R Z7134 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,Z7399,(R u4 Z155 4)⟩,⟨Z956,(R (R Z4803 u78 78) u91 91),Z956,Z956⟩,⟨Z1782,(R (R Z5583 u120 120) u127 127),Z1782,Z1782⟩,⟨Z2672,Z6594,Z2672,Z2672⟩⟩,⟨⟨Z321,(R Z3967 u126 126),(R Z7688 u30 30),Z321⟩,⟨Z1120,(R Z4913 u109 109),Z1120,Z1120⟩,⟨(R Z1972 u110 110),(R (R Z5806 u114 114) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2881 u64 64),Z6794,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R Z4298 u120 120),Z546,Z546⟩,⟨(R u121 Z1268 121),(R Z5161 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z6090,Z2145,Z2145⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6982 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z722,(R (R Z4689 u114 114) u127 127),Z722,Z722⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5382 u109 109),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u46 Z2368 46),Z6318,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3491,(R Z7182 u75 75),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z7239 u75 75),(R u1 Z12 1)⟩,⟨(R Z757 u75 75),(R Z4742 u78 78),(R Z757 u75 75),(R Z757 u75 75)⟩,⟨Z1573,(R (R Z5446 u91 91) u109 109),Z1573,Z1573⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6406,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3784,(R Z7448 u30 30),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R (R Z5707 u126 126) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6719,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4020 u78 78) u109 109),Z7810,(R u68 Z361 68)⟩,⟨Z1154,(R Z4994 u109 109),Z1154,Z1154⟩,⟨Z2009,(R (R (R Z5862 u114 114) u126 126) u127 127),Z2009,Z2009⟩,⟨(R u121 Z2936 121),Z6851,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z603,(R Z4407 u120 120),Z603,Z603⟩,⟨Z1336,(R (R Z5214 u91 91) u109 109),Z1336,Z1336⟩,⟨Z2198,(R Z6186 u75 75),Z2198,Z2198⟩,⟨Z3339,(R Z7050 u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R Z7290 u75 75),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z4767 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6459,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z243,Z3830,Z7504,Z243⟩,⟨(R u117 Z1053 117),(R (R Z4862 u78 78) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R (R Z5741 u114 114) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z6748 u75 75),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4107 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,(R (R Z5030 u109 109) u114 114),Z1177,Z1177⟩,⟨Z2033,Z5981,Z2033,Z2033⟩,⟨(R u57 Z2956 57),(R Z6908 u75 75),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z653,(R Z4566 u114 114),Z653,Z653⟩,⟨(R u32 Z1400 32),(R Z5281 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2264 u48 48),Z6240,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,Z7340,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z915 u114 114),(R Z4788 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1743,(R Z5550 u127 127),Z1743,Z1743⟩,⟨Z2648,(R Z6538 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z281,Z3879,(R Z7643 u30 30),Z281⟩,⟨Z1103,(R (R Z4889 u78 78) u114 114),Z1103,Z1103⟩,⟨(R u46 Z1935 46),(R (R Z5778 u114 114) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2818 53),Z6776,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z488 u78 78),Z4212,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1205,(R Z5080 u109 109),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6042,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6935,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z710,(R (R Z4641 u109 109) u126 126),Z710,Z710⟩,⟨Z1481,(R (R Z5312 u126 126) u127 127),Z1481,Z1481⟩,⟨(R u46 Z2302 46),Z6276,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3445,Z7142,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,Z7403,(R u68 Z160 68)⟩,⟨(R Z968 u91 91),(R (R Z4808 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,Z5663,Z1790,Z1790⟩,⟨(R Z2690 u60 60),Z6618,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z328,(R Z3980 u78 78),Z7702,Z328⟩,⟨Z1124,(R Z4929 u109 109),Z1124,Z1124⟩,⟨(R Z1976 u110 110),(R (R Z5813 u120 120) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2914 57),Z6818,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),(R Z5167 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2154 46),Z6110,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6995 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z728,(R Z4701 u126 126),Z728,Z728⟩,⟨(R u32 Z1555 32),(R (R Z5391 u109 109) u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨Z3498,(R Z7190 u75 75),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R (R Z7250 u30 30) u75 75),(R u1 Z16 1)⟩,⟨(R u32 Z764 32),(R (R Z4749 u78 78) u126 126),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5462 u91 91) u126 126),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6422,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3794,Z7454,(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R (R Z4847 u78 78) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5716 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6728,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4029 u78 78),Z7825,(R u68 Z371 68)⟩,⟨Z1158,(R Z5004 u109 109),Z1158,Z1158⟩,⟨Z2016,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2016,Z2016⟩,⟨(R u121 Z2940 121),Z6875,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z615,(R Z4481 u109 109),Z615,Z615⟩,⟨Z1340,(R (R Z5220 u91 91) u126 126),Z1340,Z1340⟩,⟨Z2215,(R Z6198 u75 75),Z2215,Z2215⟩,⟨Z3353,(R Z7058 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7296,Z35⟩,⟨Z871,(R Z4773 u78 78),Z871,Z871⟩,⟨(R u65 Z1694 65),(R (R (R Z5495 u91 91) u114 114) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,Z6474,Z2579,Z2579⟩⟩,⟨⟨Z251,Z3837,Z7567,Z251⟩,⟨(R u117 Z1062 117),(R (R Z4867 u78 78) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R (R Z5752 u126 126) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6755 u75 75),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z436 u75 75),Z4122,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1181,(R (R Z5045 u114 114) u126 126),Z1181,Z1181⟩,⟨(R Z2052 u48 48),Z5994,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2999,(R Z6914 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u46 Z659 46),(R Z4586 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u124 Z1436 124),(R Z5287 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2269 112),Z6248,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3412,Z7113,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,(R Z7356 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z926,(R (R Z4793 u78 78) u114 114),Z926,Z926⟩,⟨(R Z1762 u114 114),(R Z5561 u109 109),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2660,(R Z6550 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z301,Z3883,(R Z7647 u30 30),Z301⟩,⟨Z1110,(R (R Z4894 u78 78) u120 120),Z1110,Z1110⟩,⟨Z1951,(R (R Z5788 u126 126) u127 127),Z1951,Z1951⟩,⟨(R u53 Z2822 53),Z6782,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z500,(R Z4245 u126 126),Z500,Z500⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5107 u109 109),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2112 121),Z6054,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6940,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z714,(R (R Z4646 u109 109) u127 127),Z714,Z714⟩,⟨Z1496,(R Z5338 u126 126),Z1496,Z1496⟩,⟨(R u46 Z2354 46),Z6294,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3467,Z7165,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R Z7424 u30 30),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R Z4815 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5674 u114 114),Z1803,Z1803⟩,⟨(R (R Z2715 u114 114) u120 120),Z6642,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z333,(R (R Z3990 u78 78) u91 91),(R Z7743 u30 30),Z333⟩,⟨Z1128,(R Z4950 u126 126),Z1128,Z1128⟩,⟨Z1982,(R (R (R Z5826 u109 109) u114 114) u126 126),Z1982,Z1982⟩,⟨(R u57 Z2920 57),Z6823,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4338 u91 91) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1311 u30 30),(R (R Z5181 u114 114) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨(R (R Z3180 u30 30) u64 64),Z7004,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z739,(R (R Z4713 u120 120) u126 126),Z739,Z739⟩,⟨(R u32 Z1559 32),(R (R Z5396 u109 109) u127 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2417,Z6342,Z2417,Z2417⟩,⟨Z3505,(R Z7195 u75 75),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R Z7259 u75 75),(R u65 Z21 65)⟩,⟨(R Z780 u48 48),(R Z4754 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u32 Z1612 32),(R (R Z5472 u91 91) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6442,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3801,Z7459,(R u65 Z212 65)⟩,⟨Z1023,(R (R Z4851 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5721 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6736,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4041 u78 78) u126 126),Z7846,(R u68 Z378 68)⟩,⟨Z1164,Z5012,Z1164,Z1164⟩,⟨Z2023,Z5958,Z2023,Z2023⟩,⟨(R u121 Z2944 121),Z6892,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z637,(R Z4499 u120 120),Z637,Z637⟩,⟨Z1349,(R Z5254 u120 120),Z1349,Z1349⟩,⟨Z2232,(R Z6210 u75 75),Z2232,Z2232⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,Z7300,(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R Z4778 u78 78) u114 114),Z887,Z887⟩,⟨Z1706,(R (R Z5502 u91 91) u127 127),Z1706,Z1706⟩,⟨Z2585,(R Z6494 u30 30),Z2585,Z2585⟩⟩,⟨⟨Z258,Z3861,Z7579,Z258⟩,⟨(R u117 Z1069 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5757 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6764,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z461,(R Z4167 u114 114),Z461,Z461⟩,⟨(R u32 Z1187 32),(R (R Z5052 u120 120) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2058 112),Z6010,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3013 57),Z6921,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4607 u120 120),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1469 u30 30),(R (R Z5299 u114 114) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2275 112),(R Z6256 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3418,(R Z7128 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3692,Z7367,(R u4 Z151 4)⟩,⟨Z941,(R (R Z4798 u78 78) u127 127),Z941,Z941⟩,⟨Z1768,(R (R Z5575 u114 114) u126 126),Z1768,Z1768⟩,⟨Z2666,Z6570,Z2666,Z2666⟩⟩,⟨⟨Z306,Z3930,Z7655,Z306⟩,⟨Z1116,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1116,Z1116⟩,⟨Z1963,(R (R Z5794 u109 109) u126 126),Z1963,Z1963⟩,⟨(R (R Z2857 u120 120) u127 127),Z6787,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨Z514,(R Z4252 u127 127),Z514,Z514⟩,⟨Z1235,(R Z5140 u109 109),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3093 124),(R Z6972 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z718,(R (R Z4678 u114 114) u120 120),Z718,Z718⟩,⟨Z1531,(R Z5365 u109 109),Z1531,Z1531⟩,⟨(R u46 Z2358 46),(R Z6310 u30 30),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3472,(R Z7177 u75 75),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3749,Z7431,(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R (R Z4820 u78 78) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5679 u127 127),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6666,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4002 u78 78),(R Z7760 u30 30),(R u4 Z340 4)⟩,⟨Z1134,(R (R Z4958 u91 91) u109 109),Z1134,Z1134⟩,⟨Z1995,(R (R Z5831 u109 109) u127 127),Z1995,Z1995⟩,⟨(R u57 Z2928 57),(R Z6829 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4354 u91 91) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1325,(R (R Z5189 u120 120) u127 127),Z1325,Z1325⟩,⟨(R Z2184 u110 110),Z6158,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3235 u64 64),Z7028,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z746,(R (R Z4720 u120 120) u127 127),Z746,Z746⟩,⟨(R u32 Z1563 32),(R Z5411 u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2421,Z6366,Z2421,Z2421⟩,⟨Z3531,(R Z7200 u75 75),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34958 ok34958)
