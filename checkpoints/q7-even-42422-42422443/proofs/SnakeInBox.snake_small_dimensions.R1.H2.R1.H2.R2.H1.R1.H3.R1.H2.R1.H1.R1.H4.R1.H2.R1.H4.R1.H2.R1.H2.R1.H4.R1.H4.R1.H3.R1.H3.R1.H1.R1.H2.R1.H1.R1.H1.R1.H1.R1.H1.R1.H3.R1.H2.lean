import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 120956211675156) (lf 90117)) (node (lf 1035923583082487942) (lf 112160789856286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551622) (lf 1144026463994478646) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194637) (lf 124808529051680) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 102263507337260) (lf 972862187813208090) (lf 1646761)) (node (lf 62125695688749) (lf 123151745204268) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564237461) (lf 9298185936127558189114) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 6051198665889813790732) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 507936) (lf 10134659219)) (node (lf 68723570860077) (lf 1008901980485500974) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150593986187843141784) (lf 139652339056726) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548160517701820) (lf 1044912086343729164) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4093911061) (lf 1117018060839911524) (lf 14765391920) (lf 4093911061)) (node (lf 8486466157489772093574) (lf 139646432886836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777095) (lf 1022401787203895308) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 108861181181966) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3408241) (lf 693636810148102166) (lf 1204359)) (node (lf 15637749927) (lf 963857189192777758) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 16643981366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 1022431476434206768) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167751181) (lf 95661135872005) (lf 101165404979226) (lf 5167751181)) (node (lf 31339638464533) (lf 1008918473160097836) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 999881590043754508) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 1026933971449659397) (lf 127558113624096) (lf 47832447049751)) (node (lf 69823216672815) (lf 8265060175009817395246) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621446862) (lf 125359358771296) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3482023) (lf 7305577264003856629774) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870927) (lf 86865042833438) (lf 990906279847919676) (lf 34636696870927)) (node (lf 15638012103) (lf 1144026463994478644) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 1022398488803180558) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440955) (lf 693635708623208468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3506553) (lf 7305658333195195957270) (lf 1351813)) (node (lf 12550758563) (lf 9150611968144450551838) (lf 12550758563) (lf 12550758563)) (node (lf 101553901283135817486237712) (lf 1135043453861691446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1859646) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124972175) (lf 102263507337268) (lf 1044956070164627482) (lf 113810124972175)) (node (lf 93696104730988573316399126) (lf 1135024762163740716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 9150621000632472748108) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164280) (lf 828739301008474124) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 15301910628) (lf 11006361636) (lf 2214797333)) (node (lf 13624729795) (lf 8486466139891008454702) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095064) (lf 16912449648) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162391) (lf 7969687072256372719630) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793617) (lf 8486285987109820284958) (lf 122060286918718) (lf 53328528793617)) (node (lf 1679437) (lf 16643981364) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 1022425976996937748) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260743) (lf 81368021467156) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598021) (lf 3539327) (lf 7969885235038023893014) (lf 598021)) (node (lf 34637904994343) (lf 1035923578652311596) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151171) (lf 8265105217603160948794) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 15235481688) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 113258757996598) (lf 936845484885409824) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 139646433361964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 8486511193479468286030) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 792710504392294412) (lf 1040507) (lf 1040507))) (node (node (lf 3959644171) (lf 17046741118) (lf 118758396592166) (lf 3959644171)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260711) (lf 8560036925811680657422) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414891845003001860) (lf 918821190502891550) (lf 14899789894) (lf 88255274414891845003001860)) (node (lf 130306960662733) (lf 927843783054671926) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 124804904779802) (lf 2056429) (lf 2056429)) (node (lf 3490135) (lf 91269397528596) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3506535) (lf 108861583835156) (lf 155655)) (node (lf 3288670247) (lf 9150503881753393463326) (lf 3288670247) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 1117005965339246646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693613) (lf 2056224) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812062219) (lf 360453) (lf 6936714446720102334490) (lf 1812062219)) (node (lf 11879702673) (lf 139646432886828) (lf 11879702673) (lf 11879702673)) (node (lf 16443482261) (lf 9298276008120105762874) (lf 16443482261) (lf 16443482261)) (node (lf 16712114405) (lf 6936642381429482881036) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403111059) (lf 13691297868) (lf 122058944577568) (lf 10403111059)) (node (lf 8389107765) (lf 1144009971319881774) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 8486529212276024311894) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 990906276626694156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281669750796) (lf 1144039658738401380) (lf 936849882932035640) (lf 1279055281669750796)) (node (lf 5436416071) (lf 1008908577555300404) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022408384273760268) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 14765113358) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3539313) (lf 84672461881366) (lf 1597579)) (node (lf 12416589993) (lf 125354929586206) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125265038) (lf 1035951066443415606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 1022425979412856888) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 103364428267546) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 1135019264605519916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 13691125836) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114800375) (lf 6125012663782550487052) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546408279848181766) (lf 1144027563506122759) (lf 6936723459416915230756) (lf 84023517546408279848181766)) (node (lf 12685090993) (lf 9298077843139431333934) (lf 12685090993) (lf 12685090993)) (node (lf 9371954918370892693662) (lf 138553498501216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178761) (lf 81373390077966) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076311) (lf 10603560990) (lf 14765490236) (lf 122606218076311)) (node (lf 14564335817) (lf 1144027563506122804) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 936826794463068174) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309885) (lf 6936669407425293664276) (lf 3309885) (lf 3309885)))) (node (node (node (lf 319495) (lf 3391869) (lf 96767089967126) (lf 319495)) (node (lf 33538393350181) (lf 9371981904228622581790) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858316945) (lf 8265060181606887161914) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 124809469542470) (lf 974965) (lf 974965))) (node (node (lf 113811198828687) (lf 425989) (lf 792723697592205344) (lf 113811198828687)) (node (lf 66524279136281) (lf 15435874348) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 9372081008709192351820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 972854491231813644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 917509) (lf 14899511332) (lf 5972959257)) (node (lf 11953832472922519257092) (lf 123156980039726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 139654889193596) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 792711602964267022) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 9371729702649489375262) (lf 1818686) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 1035951066443415604) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117020815994978472) (lf 124809469132820) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457357) (lf 120956211429396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253511) (lf 10603446277) (lf 118757322850326) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 112155286732844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 125356808634426) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 127558584352872) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 123154228576310) (lf 122058139172896) (lf 5436219409)) (node (lf 103916399648923) (lf 918829986595897390) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 9150611994532729618510) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 828739301411323916) (lf 2056379) (lf 2056379))) (node (node (lf 86871821664394) (lf 1026943869269082208) (lf 6936804530807277813808) (lf 86871821664394)) (node (lf 98530627489893313900199942) (lf 1135002771931398190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 9372063007504822370404) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 96766553096206) (lf 3440941) (lf 3440941))) (node (node (lf 125355399856260) (lf 1026907583170396190) (lf 122060556337232) (lf 125355399856260)) (node (lf 121509793800333) (lf 1026922976333217846) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056431) (lf 1130506870898262042) (lf 2056431) (lf 2056431)) (node (lf 3342681) (lf 7674674278363839266836) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 114359142055956) (lf 286739)) (node (lf 3825541157) (lf 8265069173412979130398) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 1035945568885194806) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1044959919126413348) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 123154228576300) (lf 90170288537626) (lf 13624254603)) (node (lf 3959857203) (lf 1008908577555300396) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854691476) (lf 8486430127586663841868) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 990873291277369356) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1035940073407561804) (lf 122059078811680) (lf 14161240211)) (node (lf 16912982202) (lf 102266258800686) (lf 16912982202) (lf 16912982202)) (node (lf 123710025162911) (lf 1035945569556414550) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678942) (lf 122060555780108) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18144022454295) (lf 1117019160351539302) (lf 118759604551736) (lf 18144022454295)) (node (lf 5973286981) (lf 1144016568389681204) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 124803965501452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473719) (lf 675621310113693716) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 846759197344530454) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 1035953265466703926) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 15235219512) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863667727) (lf 11678031918) (lf 122056125956122) (lf 43433863667727)) (node (lf 31339772796967) (lf 1008919572671741996) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 8412724216084984234060) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 693631312589963276) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 117656670568534) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 1540272) (lf 8265069182209072152622) (lf 1540272) (lf 1540272)) (node (lf 193520556769360) (lf 136354743648356) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 675618013592076302) (lf 3293449) (lf 3293449))) (node (node (lf 999886538786652302) (lf 1116979577059901470) (lf 936856480001851454) (lf 999886538786652302)) (node (lf 5302231115) (lf 117655261069364) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 16845488142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 999883789603913748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506557) (lf 846759197478977558) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 9372062969021915398174) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085556881) (lf 9298077849736501100602) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 122059750137936) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581174406) (lf 125353251864628) (lf 122056796831776) (lf 7600842271574581174406)) (node (lf 11511308765289750265880) (lf 17046683692) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798002144061472918) (lf 123159127523406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 6789140486433576091660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 16643981317) (lf 990893084231794726) (lf 14563877015)) (node (lf 13490495683) (lf 136351119769646) (lf 13490495683) (lf 13490495683)) (node (lf 1876195) (lf 1035951067114553440) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 972855590743441422) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 10603626526) (lf 8560226106682844512324) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 1117018059967332404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 1022401787874983958) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 6936714443421567451156) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 86868935032837) (lf 127553416003606) (lf 1253509)) (node (lf 131403519221927) (lf 123151745187884) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564352197) (lf 138550948364346) (lf 14564352197) (lf 14564352197)) (node (lf 1859795) (lf 639588115048153100) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 138547391594550) (lf 120958896013344) (lf 11879456909)) (node (lf 1126003273486385306) (lf 1008901980485484590) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136903762043081) (lf 1144027563506401358) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 101164465455116) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 837756402512576650) (lf 1135030260460388448) (lf 936845484885524528) (lf 837756402512576650)) (node (lf 118211393167559) (lf 112155286749236) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 9298276032309361573990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 103363622961166) (lf 3359023) (lf 3359023))) (node (node (lf 88858040197222780681601030) (lf 1144001175226859550) (lf 14765719640) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 963882476215304246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 1022435873004388378) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 846758097967349780) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 14899380244) (lf 1204357)) (node (lf 7046897705) (lf 9150512888952648220702) (lf 7046897705) (lf 7046897705)) (node (lf 122609439694991) (lf 15033172022) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 1022431475763118118) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 8926396460) (lf 96767358402586) (lf 11476885643)) (node (lf 12550824083) (lf 1144016568389681196) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9371873843126332932172) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 675616912067182604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 1144026464464650316) (lf 1044949469739221024) (lf 10182836929063844724740)) (node (lf 34638576082975) (lf 9371783754641110941742) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579599) (lf 1144031961552912470) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443678942) (lf 127552744914956) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 34636831121431) (lf 1135043454465704056) (lf 127555697705016) (lf 34636831121431)) (node (lf 7047159881) (lf 1026932871938015284) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243941) (lf 124809334849548) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 7674521155976508391444) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3408249) (lf 122055857274902) (lf 303109)) (node (lf 3959775243) (lf 9298167906335885885470) (lf 3959775243) (lf 3959775243)) (node (lf 62127843418129) (lf 1144039658134208566) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 16845865020) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370723245044590043142) (lf 1116988374025961518) (lf 990906277566218266) (lf 81605370723245044590043142)) (node (lf 34638307581975) (lf 1008923970718318636) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1026932872743518284) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306077785) (lf 84671790792716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910037) (lf 15033171973) (lf 990893084097576996) (lf 1677910037)) (node (lf 4765294659) (lf 9371873826633658515502) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 136354877866086) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 82472901722126) (lf 3244303) (lf 3244303))) (node (node (lf 2214846489) (lf 7600842271570151194654) (lf 120960238354494) (lf 2214846489)) (node (lf 13758980235) (lf 15033172020) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 124804502126612) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 747678904554356756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598023) (lf 3408255) (lf 120956345892886) (lf 598023)) (node (lf 90673421238059478307602444) (lf 927837185984806956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1008921229322190992) (lf 927843785336537146) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 15235416144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731791) (lf 136347495333895) (lf 891803990382395424) (lf 2214731791)) (node (lf 136351858360472) (lf 126451354222636) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287348761) (lf 136353267253326) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 7674584201973245181964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878684850667668) (lf 16912523388) (lf 122056931262502) (lf 972878684850667668)) (node (lf 13758963909) (lf 1008901981559586862) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 1144037459111051360) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 7674584203072756809742) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 1116979577059967006) (lf 127556503011396) (lf 1351717)) (node (lf 114912724082829) (lf 138546787516468) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1022431474689376278) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 8560027921910960783380) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 3490021381) (lf 828746997589868570) (lf 1384593)) (node (lf 1071953480082866318) (lf 112155286749228) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832836805) (lf 9298167921729048674362) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 7969633027961332547596) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 118753161887776) (lf 1204243)) (node (lf 33539064504365) (lf 1144009971319865390) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272217) (lf 126458199326806) (lf 15101272217) (lf 15101272217)) (node (lf 139104127525053) (lf 103363488743436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1812111373) (lf 1035953267681312868) (lf 107763951239216) (lf 1812111373)) (node (lf 127008023109831) (lf 123151745204276) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427854647335) (lf 1144052852273938544) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522863) (lf 1044913185855356942) (lf 3522863) (lf 3522863))) (node (node (lf 127005338427555) (lf 8412553054010376405022) (lf 15571058792) (lf 127005338427555)) (node (lf 8707854109071898083468) (lf 1035940071326974006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 16845586458) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 103364025614356) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 1044916484390240276) (lf 155653)) (node (lf 1035923583015338118) (lf 8265060166213724373022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364581849158054887438) (lf 963883575726948406) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 124809065988128) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 112155286667269) (lf 120956614082586) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 126450682740780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 9371972912422530613306) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 6124985642184786214924) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 1135009369000722439) (lf 936856480001851424) (lf 10403094675)) (node (lf 8389107771) (lf 1026916379263418414) (lf 8389107771) (lf 8389107771)) (node (lf 15101305037) (lf 8486511197877514797142) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 9395748876) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4093911053) (lf 1117018059967332359) (lf 14899609648) (lf 4093911053)) (node (lf 8486466157489704943750) (lf 918836583665713204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 1130488178260787212) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 999913476015652878) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3441009) (lf 7674539171474529533974) (lf 1335431)) (node (lf 11879653541) (lf 9150548917749667250206) (lf 11879653541) (lf 11879653541)) (node (lf 8191291231262545068174) (lf 16912449590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 936845487771353136) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017446539126980612) (lf 95661135872007) (lf 846761396502233114) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 1035940071326973996) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 123158993305676) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 8559964867118130970636) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 1035941172919189582) (lf 1802272) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 8412634127599762243630) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926440472734) (lf 126458870415456) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 7674512145478718750734) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 837756396002181150) (lf 114361826410556) (lf 34636696838159)) (node (lf 14027399365) (lf 13825065012) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 1022401787338113038) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473723) (lf 6125012668180596998164) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3187075) (lf 7674593214670058078230) (lf 1613957)) (node (lf 12550758539) (lf 9371972897029367824414) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298454544) (lf 1144052852273938486) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 15235317828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96217938911371) (lf 112155286732805) (lf 14765211674) (lf 96217938911371)) (node (lf 1515577) (lf 1144031961552699436) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 9298194953222417596492) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466033208) (lf 846753699786391564) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 15301927012) (lf 114360215797796) (lf 3825410069)) (node (lf 14161600707) (lf 963865985285799982) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095056) (lf 17046683760) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211543) (lf 999883789201260558) (lf 3211543) (lf 3211543))) (node (node (lf 6509830161) (lf 783713204097630238) (lf 14496235582) (lf 6509830161)) (node (lf 42336231399437) (lf 16912449588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 1022431474555158548) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342663) (lf 891794094777696276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 86864908500997) (lf 108861718052886) (lf 598033)) (node (lf 26941189316623) (lf 95665028186156) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 963872582355566650) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 16846094424) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 117653515976709) (lf 11811553312) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 1144052852273938476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584074776) (lf 1008919573745631310) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 7674638245168773726220) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 17046683655) (lf 14765309990) (lf 10404224882845061103626)) (node (lf 56630151028807) (lf 1035923579323858990) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307766132933) (lf 1135032458745348196) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309863) (lf 91268994875406) (lf 3309863) (lf 3309863))) (node (node (lf 92370051022980) (lf 963857187447685150) (lf 127556637229126) (lf 92370051022980)) (node (lf 121510062301325) (lf 963872580610506806) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 137999044313114) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 7674638249566820237332) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 990906277163565076) (lf 155659)) (node (lf 3825541159) (lf 9371864810638310735902) (lf 3825541159) (lf 3825541159)) (node (lf 122609573945547) (lf 14362001462) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501005) (lf 1022408385884373028) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 1089580) (lf 738675005445144602) (lf 9597722763)) (node (lf 97318457376912) (lf 918836583665713196) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443285653) (lf 7896134317226884448332) (lf 16443285653) (lf 16443285653)) (node (lf 2040053) (lf 666609714825691148) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 13690830855) (lf 13153894432) (lf 12013723795)) (node (lf 8389107757) (lf 7527109347266800336942) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295948) (lf 1026938370301657174) (lf 138553499295948) (lf 138553499295948)) (node (lf 1720444884832141374) (lf 8560226075896518934540) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1279055281267048460) (lf 126452763590758) (lf 122058139222072) (lf 1279055281267048460)) (node (lf 5973286983) (lf 1026922976333217844) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 1022418279878557708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 1044957168870948878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3359091) (lf 738672804677025814) (lf 1335443)) (node (lf 15637815465) (lf 126454441230366) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092016033906830) (lf 123152819290166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 1022431476971077688) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 963865983540641797) (lf 882790193923866650) (lf 112159649513604)) (node (lf 93091568007182266614972436) (lf 1144026463994478636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748167) (lf 136353133035596) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 6493947545257412608012) (lf 16712130791) (lf 16712130791))) (node (node (lf 118208171532435) (lf 14362386518) (lf 91270471270436) (lf 118208171532435)) (node (lf 12617973936) (lf 9371864819434403758126) (lf 12617973936) (lf 12617973936)) (node (lf 1144036915261587614) (lf 139653010145376) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211529) (lf 5682272792713718054926) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076303) (lf 1008893184392396830) (lf 1044957171957956668) (lf 122606218076303)) (node (lf 15638077641) (lf 14362001460) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227497) (lf 1022431474152505358) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244351) (lf 693635710636474388) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3416479) (lf 7674674279463350894614) (lf 581639)) (node (lf 26941055082509) (lf 1134993975838375966) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 8412634134196832010298) (lf 123709085573321) (lf 123709085573321)) (node (lf 958547) (lf 1044959921408114758) (lf 958547) (lf 958547))) (node (node (lf 6420178585566483398790) (lf 1089588) (lf 828752495148040224) (lf 6420178585566483398790)) (node (lf 66524279119913) (lf 917548) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 117661569302606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 120955674558476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 1089648) (lf 127554355527716) (lf 5973155865)) (node (lf 97926681079912863791333380) (lf 125356003328046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 8486529217773582450784) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 846754799298019342) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 86865042898974) (lf 15570108478) (lf 11208532131)) (node (lf 12248998395249496195084) (lf 123152819290164) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909421) (lf 1044959918052671508) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 122055723057172) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384583) (lf 10604290078) (lf 14765178902) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 113254932578348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 126456320278586) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1859806) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 123154362794038) (lf 1044936275599491104) (lf 9731956877)) (node (lf 103916399583387) (lf 927837185984856110) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 1035941171509903438) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7231952416195958210572) (lf 2072701) (lf 2072701))) (node (node (lf 102265185853586) (lf 123152819290117) (lf 7231952435987167510576) (lf 102265185853586)) (node (lf 98531217785703672605851654) (lf 1144009971320356910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 9372081021903331885156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 8560117990604973473806) (lf 3457325) (lf 3457325))) (node (node (lf 125355601207428) (lf 1035914782559354910) (lf 14765654096) (lf 125355601207428)) (node (lf 130305886822541) (lf 102262098051126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958091) (lf 137999044558874) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 118757188632596) (lf 548883)) (node (lf 7046766629) (lf 8412643126002923978782) (lf 7046766629) (lf 7046766629)) (node (lf 131406606508239) (lf 117655261069366) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 15235055652) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 125351036813317) (lf 6789149501329412243482) (lf 10403045515)) (node (lf 3557187603) (lf 102262098051116) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070428668052) (lf 927853680941187148) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 999880490532110348) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 112159112429644) (lf 13288128544) (lf 1220629)) (node (lf 34638576148527) (lf 8264979110216524578862) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862863) (lf 9150621006130030886998) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204511772910) (lf 1044956069225103372) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18144022454287) (lf 1117019159478976519) (lf 1044956072177893432) (lf 18144022454287)) (node (lf 7047028805) (lf 927853678659469364) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 1022425976460066828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522871) (lf 6789077440436839301140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3539315) (lf 82467533094934) (lf 1089541)) (node (lf 3959791659) (lf 139648580960286) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 125351842578486) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 1130517868296405052) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 1026916379263352837) (lf 1044919782925123610) (lf 81604190059559036492267526)) (node (lf 34638441930791) (lf 1035941170838618156) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 1008918474234003532) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7674539165976971395084) (lf 16577781975) (lf 16577781975))) (node (node (lf 963857191877664902) (lf 117656804786262) (lf 96768029491236) (lf 963857191877664902)) (node (lf 1507504) (lf 8412643134799017001006) (lf 1507504) (lf 1507504)) (node (lf 193520556769312) (lf 138553766936676) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 7305586271203111387150) (lf 3326217) (lf 3326217))) (node (node (lf 122056462254230) (lf 1144001175226777630) (lf 13153894462) (lf 122056462254230)) (node (lf 5302214667) (lf 1117010363385823284) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 1022399588717477908) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 8559982885914686996500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3539325) (lf 103364159832086) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 95661135872044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322191048) (lf 9371864826031473524794) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974899) (lf 124809469624400) (lf 974899) (lf 974899))) (node (node (lf 7600842271574514024582) (lf 125351036878855) (lf 1044925280483049504) (lf 7600842271574514024582)) (node (lf 11511308765289616048152) (lf 123152819290156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798001593970114710) (lf 125358150811726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 6936714439023520940044) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 16644087928) (lf 101166210285606) (lf 12416393365)) (node (lf 13758931139) (lf 138550143057966) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 9298194964217533874272) (lf 1892579) (lf 1892579)) (node (lf 3408159) (lf 122055320403982) (lf 3408159) (lf 3408159))) (node (node (lf 12013854883) (lf 1008893184392462366) (lf 114362363281476) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 1144039658134208564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 738671706910261268) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 86870344990750) (lf 738675003700281370) (lf 1384581)) (node (lf 131403519221903) (lf 7516618796) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352149) (lf 139650460008506) (lf 14564352149) (lf 14564352149)) (node (lf 1859763) (lf 6493893502061884063756) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 12482723845) (lf 122058407641120) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 1026916379263402030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 9372062995410194464846) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690684) (lf 846753699920838668) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214813717) (lf 1144037459580928096) (lf 122057602351152) (lf 2214813717)) (node (lf 118211393151171) (lf 113254932594740) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 9372063008604333998182) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 972855590743687182) (lf 3408175) (lf 3408175))) (node (node (lf 88859811084653856798556166) (lf 7896044219945569435678) (lf 14899937368) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 13690830902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 124809334964250) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 990895282047123476) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 127553281785876) (lf 1335429)) (node (lf 11342766245) (lf 9298086841542593069086) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491847) (lf 15301640246) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211047) (lf 1044959919260631078) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 136348368306220) (lf 828746997992718362) (lf 13624369291)) (node (lf 102266595197074) (lf 927853678659469356) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106587207) (lf 117661435084876) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6936651388628737638412) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 13825064965) (lf 13959299104) (lf 83572884127876)) (node (lf 69823216705583) (lf 7600977388355065577518) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609976598687) (lf 9298276023513268551766) (lf 122609976598687) (lf 122609976598687)) (node (lf 3195139) (lf 5534689832924518449166) (lf 3195139) (lf 3195139))) (node (node (lf 34636831121423) (lf 1144052852743716988) (lf 12616974396) (lf 34636831121423)) (node (lf 13490512069) (lf 1035940071326974004) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 124809469067276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 7969669061156398088212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3424633) (lf 1044917583901622294) (lf 565253)) (node (lf 11745452195) (lf 9371954882630858309662) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1117019159478976566) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712428351662) (lf 114355853721662) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87420906365067) (lf 1135002772535476270) (lf 114359544709146) (lf 87420906365067)) (node (lf 93696104730989123407855654) (lf 1035945568885194796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631495) (lf 9150611993433217990732) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528305946681) (lf 738667307118886924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797335) (lf 15033475168) (lf 846766894060372004) (lf 2214797335)) (node (lf 5570601027) (lf 117659421818926) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 138553901154406) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 6125012664882062114830) (lf 3260687) (lf 3260687))) (node (node (lf 2214846481) (lf 7895990176750040891422) (lf 122059749982270) (lf 2214846481)) (node (lf 13893198019) (lf 15301640244) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899593) (lf 1022413882368851988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 792714901499150356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 139269) (lf 3441023) (lf 122055857520662) (lf 139269)) (node (lf 1433647) (lf 963865983540641836) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 9150512904345811009594) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 16846028880) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 138547391594548) (lf 122056931065888) (lf 3288473615)) (node (lf 1531963) (lf 1117019159478976556) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 138552290541646) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531562716496056) (lf 90169349013516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 16912449543) (lf 11140579366) (lf 1269787)) (node (lf 15369576645) (lf 9298167915131978907694) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 9372081019704308629600) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8560027918612425900046) (lf 3195173) (lf 3195173))) (node (node (lf 55528894275619) (lf 1134993975837884446) (lf 114362497499206) (lf 55528894275619)) (node (lf 121509793849485) (lf 139646433361972) (lf 121509793849485) (lf 121509793849485)) (node (lf 109412288176133264657432618) (lf 124809469149206) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 90169885884436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 8925904940) (lf 846761396367786010) (lf 1646737)) (node (lf 1071953480082833550) (lf 113254932594732) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443482329) (lf 9371954898024021098554) (lf 16443482329) (lf 16443482329)) (node (lf 8389599349) (lf 78074720927756) (lf 8389599349) (lf 8389599349))) (node (node (lf 1543675923) (lf 1035930177802911802) (lf 14764458016) (lf 1543675923)) (node (lf 4094124085) (lf 918829986595913774) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 14362214486) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054703836) (lf 891789696731430924) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4093861909) (lf 125353251962980) (lf 108863462883376) (lf 4093861909)) (node (lf 7896134315035445444742) (lf 125351036895284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 1022395190134030348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 9529966606) (lf 3178801) (lf 3178801))) (node (node (lf 783718705347707014) (lf 837756399626174494) (lf 15571075176) (lf 783718705347707014)) (node (lf 1695823) (lf 112157702848566) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 124806918242336) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 891794094777942036) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 9932619796) (lf 548869)) (node (lf 1384489) (lf 8486421095098641645598) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551566) (lf 13825065014) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501029) (lf 15235514400) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 112159112134700) (lf 122056125710362) (lf 1138699)) (node (lf 11216124826914795094032) (lf 7516635180) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482309) (lf 1135009369001164858) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 6493920523659648335884) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 1144016568389681157) (lf 972885277557686304) (lf 12013707411)) (node (lf 4094074925) (lf 95665028251694) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1008923971792142422) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 107761535320076) (lf 2089087) (lf 2089087))) (node (node (lf 4093812749) (lf 1135032459349426276) (lf 127555160834096) (lf 4093812749)) (node (lf 1646665) (lf 963872580610506804) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 124803965255692) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391797) (lf 114358739402766) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3457393) (lf 999883789738131478) (lf 1204363)) (node (lf 12416524453) (lf 9298122870339612098590) (lf 12416524453) (lf 12416524453)) (node (lf 8781587041621250719886) (lf 17046683702) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 11811971120) (lf 7449927759) (lf 7449927759))) (node (node (lf 112709673787531) (lf 837765192095219717) (lf 990895282449776666) (lf 112709673787531)) (node (lf 64324987297813) (lf 112157702848556) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 125358016593996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 82472767504396) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 113258624057422) (lf 1818656) (lf 84023517438318590189256710)) (node (lf 69823216607263) (lf 918829989012013102) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144037465621446814) (lf 15033303136) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3547567) (lf 7969660050658608447502) (lf 3547567) (lf 3547567))) (node (node (lf 10551816850933027127310) (lf 927828389891768350) (lf 118759872987196) (lf 10551816850933027127310)) (node (lf 14564270277) (lf 1008919572671742004) (lf 14564270277) (lf 14564270277)) (node (lf 66527500754985) (lf 1130488178395004942) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506491) (lf 6493947549655459119124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3219847) (lf 990883187553255446) (lf 122887)) (node (lf 837765199679471754) (lf 1035914783230836766) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461164236816) (lf 7600977394952135344186) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225344864161882050265136) (lf 16845930564) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113810124955787) (lf 113254932578309) (lf 14899429402) (lf 113810124955787)) (node (lf 66524279136309) (lf 15033172012) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068439) (lf 1135019264605814860) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456473) (lf 76969974956044) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 15435874309) (lf 1044956070835716132) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 9150548926545760272430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 138555109113976) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227927) (lf 84671925010446) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 9150368773764572102686) (lf 14899970110) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 17046683700) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1022435872601735188) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375437) (lf 936830091722489876) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 963857187447488517) (lf 7969930271034297679894) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 1116988373152940076) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761491) (lf 9150548933142830039098) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 1859804) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 442373) (lf 101159230963744) (lf 3288604689)) (node (lf 94905178115550791936065562) (lf 95661135921198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900407449987383320) (lf 9371954909019137376334) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072827) (lf 8560081960708442816524) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776339) (lf 17046757502) (lf 14899527718) (lf 102815008776339)) (node (lf 56630687899719) (lf 9298194936729743179822) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644005) (lf 1144039658134306916) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 7674638246268285353998) (lf 3375405) (lf 3375405))) (node (node (lf 1026913085091496068) (lf 10603642910) (lf 8560262142076933308496) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 12482723894) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 1022418280818081818) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 96766955749396) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3228009) (lf 999913476418306068) (lf 286731)) (node (lf 7046766631) (lf 7896134291938117009438) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945543) (lf 1008923970718318646) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389500973) (lf 1022418281489170468) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 360455) (lf 990882088310046746) (lf 10403029131)) (node (lf 1466419) (lf 927843783054671916) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 113263388508236) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 7231790286609372577804) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 1026932871938015237) (lf 936857579513495584) (lf 14161207443)) (node (lf 11658900734477227950124) (lf 7600896323561772761134) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 123710025162959) (lf 9150611998930776129622) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832075838) (lf 114358605185036) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279055281669701644) (lf 126452897808486) (lf 12348538936) (lf 1279055281669701644)) (node (lf 7047028807) (lf 102262098051124) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 1022420478901846028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 14899331086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3391859) (lf 792716001010778134) (lf 1597587)) (node (lf 15637881001) (lf 10604118046) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1135030259721961526) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1022435875017654328) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159850864772) (lf 963865983540641799) (lf 972862187813453850) (lf 112159850864772)) (node (lf 93091568025196665124454420) (lf 963883575726948396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 138552156323916) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 6789095450437302304780) (lf 16712130775) (lf 16712130775))) (node (node (lf 711652314142883974) (lf 1026938371845161046) (lf 6789194542823244169252) (lf 711652314142883974)) (node (lf 12617973936) (lf 7896134300734210031662) (lf 12617973936) (lf 12617973936)) (node (lf 1843297) (lf 126459138850916) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 675618011578810382) (lf 3227913) (lf 3227913))) (node (node (lf 122606218043535) (lf 1035914782559272990) (lf 14899707964) (lf 122606218043535)) (node (lf 15638143177) (lf 1008923970718318644) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 1022435872199081998) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309887) (lf 7674539170375017906196) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1171591) (lf 3441021) (lf 990893083158052886) (lf 1171591)) (node (lf 33538393350157) (lf 1144001175227334686) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573265) (lf 918836586081779770) (lf 123709085573265) (lf 123709085573265)) (node (lf 958515) (lf 15235334214) (lf 958515) (lf 958515))) (node (node (lf 7600770206283894702214) (lf 123151745187845) (lf 846766893925957664) (lf 7600770206283894702214)) (node (lf 66524279119897) (lf 16643981356) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 963883577471844430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 122055186186252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 917511) (lf 96768163708966) (lf 10268893333)) (node (lf 11953940559313576148996) (lf 126455514972206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811075) (lf 1026943867859796064) (lf 811075) (lf 811075)) (node (lf 3162395) (lf 78069486583822) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 837756396002246686) (lf 108864805060676) (lf 11476967587)) (node (lf 100344827885064449117683724) (lf 1135030259721961524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 15234924564) (lf 893003) (lf 893003)) (node (lf 3408207) (lf 9932374036) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646727) (lf 10604306462) (lf 1044957169407819798) (lf 1646727)) (node (lf 97318524510351) (lf 117653515960364) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 12483166266) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 2056414) (lf 2056403) (lf 2056403))) (node (node (lf 11879456911) (lf 125353251864630) (lf 12348489760) (lf 11879456911)) (node (lf 1126003273486450858) (lf 963865983540690990) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564384921) (lf 9150621001731984375886) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756268) (lf 7674674273965792755724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102265185853578) (lf 123154228707424) (lf 8560136023695180660784) (lf 102265185853578)) (node (lf 98531217821732469624815622) (lf 9372080992216517935150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 1135033558256975974) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506477) (lf 101164599672846) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 1116979577059983390) (lf 14899871824) (lf 1368103)) (node (lf 130306960629901) (lf 1144016568389681206) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958059) (lf 1022425977399590938) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 8560117993903508357140) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 122060555845652) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 8486430102297896402974) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945487) (lf 1117010363385823286) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484301) (lf 1022425978204897318) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 125353251864620) (lf 747682204699901978) (lf 11476787339)) (node (lf 3959873587) (lf 1116994970222805036) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269451923604) (lf 9150512914241415659596) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079))) (node (node (lf 3556941843) (lf 1117004866700378188) (lf 972891874627551264) (lf 3556941843)) (node (lf 34638576148511) (lf 8412553062806469427246) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025097375) (lf 9298194958719975735382) (lf 123710025097375) (lf 123710025097375)) (node (lf 140204511772894) (lf 14765096972) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 34636831121435) (lf 138547391594608) (lf 14765457464) (lf 34636831121435)) (node (lf 5973352521) (lf 13690830900) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 1022431474018287628) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 6936651393026784149524) (lf 3178809) (lf 3178809)))) (node (node (node (lf 106501) (lf 3252619) (lf 936831191234117654) (lf 106501)) (node (lf 3959808043) (lf 8412724190796216795166) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 1117018059967332406) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 1130522266342981692) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370651179753903570950) (lf 1035923580733145134) (lf 10335272986) (lf 81605370651179753903570950)) (node (lf 34638441930775) (lf 113257214492716) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 9371954907919625748556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 990876589812301836) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 1117010364392734806) (lf 6936804524210208047140) (lf 963857191810515078)) (node (lf 12617973936) (lf 8486430111093989425198) (lf 12617973936) (lf 12617973936)) (node (lf 193520556703776) (lf 139653278580836) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195149) (lf 7674521152677973508110) (lf 3195149) (lf 3195149))) (node (node (lf 122056462254222) (lf 783713200071098398) (lf 972886377069330494) (lf 122056462254222)) (node (lf 13893214411) (lf 1135024762163740724) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1022401787740766228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 84672327663636) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204807) (lf 3359103) (lf 936831191234363414) (lf 204807)) (node (lf 90673421238059478307651596) (lf 837765192095219756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8265082710607389065360) (lf 113262180548666) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 1044959922079203408) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 7516618757) (lf 11006148640) (lf 1187857)) (node (lf 16711622825) (lf 1135030259721961516) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 126457662455886) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 738667308863750156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 16643981319) (lf 103365233573926) (lf 14563877013)) (node (lf 125907840311491) (lf 139649654702126) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 9371981940512506298464) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 1044913185855111182) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 1035914782559338526) (lf 8560262135479863541828) (lf 12013887651)) (node (lf 114912724082885) (lf 126451354222644) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 1022418280549646358) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 7231862348601457147924) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 86868935032839) (lf 747682203089240090) (lf 1646725)) (node (lf 792729753094504590) (lf 139646432870444) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832787653) (lf 8412724206189379584058) (lf 14832787653) (lf 14832787653)) (node (lf 1728691) (lf 639588117061419020) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 12483338298) (lf 12616957984) (lf 14027202705)) (node (lf 1126002723126591642) (lf 95665028235310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 123159664394326) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 990895281510252556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813709) (lf 1144037459715145824) (lf 11811668016) (lf 2214813709)) (node (lf 127007486173379) (lf 117653515976756) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 9372081023002843512934) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440943) (lf 120955809021966) (lf 3440943) (lf 3440943))) (node (node (lf 88859811120682653817520134) (lf 102265185058846) (lf 127557845188696) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 1008918473160097846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 1044959918455324698) (lf 2056363) (lf 2056363)) (node (lf 3514795) (lf 999902481301864468) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 693636808134836246) (lf 1597573)) (node (lf 11879653543) (lf 117658348077086) (lf 11879653543) (lf 11879653543)) (node (lf 122609439662223) (lf 15435874358) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 15235072038) (lf 8523751535) (lf 8523751535))) (node (node (lf 5167489035) (lf 138547391594540) (lf 999900282681229338) (lf 5167489035)) (node (lf 33538930286629) (lf 963882476215304236) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 963882477960216652) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 675616914080448524) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 13825515598) (lf 14496235552) (lf 1237015)) (node (lf 69823216705567) (lf 7896125293534955274286) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579551) (lf 9372062999808240975958) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293443) (lf 666610812324053006) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 783713199668428830) (lf 107764756545596) (lf 17044242358287)) (node (lf 14027399367) (lf 112157702848564) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498665) (lf 1044959917515800588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359035) (lf 8559964871516177481748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3449251) (lf 10066591766) (lf 1155205)) (node (lf 12550791339) (lf 8486529181489698734110) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1144040757645852726) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 124808529051710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96216999387275) (lf 1144009971790233646) (lf 118757591285786) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 117655261069356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 9371972922318135263308) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 747674506507845644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 15033491552) (lf 103365099356196) (lf 3825410071)) (node (lf 13356277955) (lf 8265105211006091182126) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 139653412798566) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 693632412101591054) (lf 3326223) (lf 3326223))) (node (node (lf 6509830175) (lf 95668115193886) (lf 1044949469739221054) (lf 6509830175)) (node (lf 13893197963) (lf 15435874356) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 1022418280415428628) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 828743699054985236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204805) (lf 3473791) (lf 1044917583901868054) (lf 204805)) (node (lf 26941189349415) (lf 11677319212) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229187940496) (lf 9298086856935755857978) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 124809469689944) (lf 2056437) (lf 2056437))) (node (node (lf 5435957263) (lf 139646432870405) (lf 11140382752) (lf 5435957263)) (node (lf 34638710399003) (lf 1144040757645852716) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 139651802185806) (lf 66526963769369) (lf 66526963769369)) (node (lf 1121530463204868280) (lf 7674593209172499939340) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3959676955) (lf 16912539772) (lf 108862791794726) (lf 3959676955)) (node (lf 15369609413) (lf 9371954891426951331886) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 90169483231246) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1144001175226843166) (lf 118760544075846) (lf 55528894341157)) (node (lf 121510062301381) (lf 1144052852273938484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 1044959918186889238) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 6789149498030877360148) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384601) (lf 3624239109) (lf 84666556350490) (lf 1384601)) (node (lf 1071952929991475342) (lf 117653515976748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 1026922977138868282) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 5682263784414951669772) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 102263507779642) (lf 14898675744) (lf 1812127763)) (node (lf 68723570860085) (lf 963865983540707374) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711884953) (lf 136353804124246) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703804) (lf 936825693676224524) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4093861901) (lf 125353386180708) (lf 114361021104176) (lf 4093861901)) (node (lf 8486430125394151096454) (lf 126450682740788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 1022398488668962828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 7674728318260832927758) (lf 3211569) (lf 3211569))) (node (node (lf 8486285992611741450374) (lf 9371783745845017919518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 1117004865827602486) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 124807186710560) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 936830091722735636) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 107762072190996) (lf 90119)) (node (lf 2751782949) (lf 918821192918990878) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758518798) (lf 1008919572671742006) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315693645) (lf 1859616) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 112155286667271) (lf 10335027226) (lf 1006739467)) (node (lf 11879702697) (lf 136347495350316) (lf 11879702697) (lf 11879702697)) (node (lf 14832672917) (lf 1144016568390123578) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 6789068428839538032652) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 13690830853) (lf 120959432949792) (lf 14161191059)) (node (lf 68723570810925) (lf 1135002771930923054) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 9298167937122211463254) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141422) (lf 108861046964236) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1279055281669750804) (lf 1144039658604183652) (lf 103366441533496) (lf 1279055281669750804)) (node (lf 4899528773) (lf 12482723892) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 1022407284762116108) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 118756785979406) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8559982887014198624278) (lf 1335435)) (node (lf 15637749925) (lf 123155906297886) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297806) (lf 1026943867054456886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 15235153968) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 837765192095219719) (lf 8560136011600552755226) (lf 79174300680324)) (node (lf 93091568025198314593337380) (lf 1117004865827602476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 126457528238156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 693631310576697356) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1144027563506122757) (lf 15570108448) (lf 84023517546404981246148614)) (node (lf 11732412989545260630046) (lf 9150503890549486485550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1144037465621381278) (lf 136354475212896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3383707) (lf 8559955861018387841038) (lf 3383707) (lf 3383707))) (node (node (lf 87421577519247) (lf 963857187447603230) (lf 1044956072446328892) (lf 87421577519247)) (node (lf 15638012101) (lf 113257214492724) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 1022425976594284558) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 6789095454835348815892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3375485) (lf 91269531746326) (lf 188423)) (node (lf 24741897609229) (lf 9150620975343705309214) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 112162668904506) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 1022431477910601798) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198697611) (lf 117653515960325) (lf 127553684439066) (lf 113811198697611)) (node (lf 66524279136297) (lf 15301640236) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 1144026463994773580) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 936825693675978764) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825475609) (lf 15436128358) (lf 14765293604) (lf 3825475609)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 139654620758136) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277079) (lf 747675606019473422) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 9297942726354516951070) (lf 1802302) (lf 1335331)) (node (lf 59928551661581) (lf 1026943867054456884) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 124809334915092) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391821) (lf 972858889278324756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187975) (lf 963857187447488519) (lf 114359276273686) (lf 1187975)) (node (lf 34637770711055) (lf 1144009971319816236) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 123157785346106) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 2056412) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1089590) (lf 972878680487821344) (lf 5436088337)) (node (lf 94905178124557991190806554) (lf 837765192095268910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272279) (lf 1026933972255146062) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 96766418878476) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776331) (lf 1026943867054456837) (lf 127554489745446) (lf 102815008776331)) (node (lf 56630687948871) (lf 9371981913024715604014) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 9298276031209849946212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 8560081961807954444302) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 1008893184392478750) (lf 118761215164496) (lf 1026913085091496068)) (node (lf 130306960629957) (lf 1008908577555300406) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958115) (lf 1022420479841370138) (lf 1958115) (lf 1958115)) (node (lf 3277145) (lf 828743699457835028) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3260777) (lf 8560226080294565445652) (lf 548875)) (node (lf 3288670245) (lf 113260301500446) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967751) (lf 1026938369496236086) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315497005) (lf 1022420480512458788) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 123151745122309) (lf 999889287564787738) (lf 11476770955)) (node (lf 3691421747) (lf 12482723884) (lf 3691421747) (lf 3691421747)) (node (lf 990910679371776148) (lf 8412643151291691417676) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2072821) (lf 7674512144379207122956) (lf 2072821) (lf 2072821))) (node (node (lf 12013756563) (lf 1026932874152804428) (lf 972886377069330464) (lf 12013756563)) (node (lf 16980091067) (lf 7896044228741662457902) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 9371972927815693402198) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529086) (lf 118756651761676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 1117019159478976517) (lf 114361557975096) (lf 1302559)) (node (lf 5436416069) (lf 1135009369000722484) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 1130506869958737932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 127552879132686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3424627) (lf 828744798566613014) (lf 1597603)) (node (lf 1400875) (lf 136350046027806) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 1144037459110920246) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1044959920468590648) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 11677319173) (lf 120956614328346) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 13825065004) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 139651667968076) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 6936669403027247153164) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 1035945571099918422) (lf 7674638258362913259556) (lf 7895918115861830975622)) (node (lf 1540280) (lf 113261375242286) (lf 1540280) (lf 1540280)) (node (lf 53332287299617) (lf 15301738596) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 6936651389728249266190) (lf 3260681) (lf 3260681))) (node (node (lf 87421510402190) (lf 86868935147550) (lf 127555966140476) (lf 87421510402190)) (node (lf 1663051) (lf 1035945568885194804) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 15234875406) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 990876590349172756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3473789) (lf 101165136543766) (lf 1237127)) (node (lf 33538124849165) (lf 9298275992726942973982) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556937) (lf 9150503897146556252218) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 1022435876628267088) (lf 974947) (lf 974947))) (node (node (lf 7600842263877932630150) (lf 125351036878853) (lf 972867685371379744) (lf 7600842263877932630150)) (node (lf 11511025036863824265240) (lf 16912449580) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 9150548944137946316878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 9395503116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393367) (lf 1106032) (lf 7674674288259443916838) (lf 12416393367)) (node (lf 11953940561512800755716) (lf 11677859886) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811043) (lf 9371972933313251541088) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 936826793187606542) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 918821190502875166) (lf 7969930296323065118788) (lf 12013838499)) (node (lf 12249124497688531386380) (lf 1144037459110920244) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 16845537300) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 6789140490831622602772) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 1035914784640122910) (lf 14899396630) (lf 1187973)) (node (lf 97318524477583) (lf 426028) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836819) (lf 136351925076026) (lf 14832836819) (lf 14832836819)) (node (lf 2056371) (lf 15571116136) (lf 2056371) (lf 2056371))) (node (node (lf 14026940559) (lf 8926396470) (lf 103358254252064) (lf 14026940559)) (node (lf 1126003273486450842) (lf 11677368366) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904298930391) (lf 9371981930616901648462) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 7969822179145682452492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102264984453258) (lf 1135030260326170720) (lf 103365904662576) (lf 102264984453258)) (node (lf 98531217821735768226848774) (lf 102258474139700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 1144040757645934694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 8560136005003482988558) (lf 3522861) (lf 3522861))) (node (node (lf 56628540203047) (lf 1134993975837900830) (lf 127557308317776) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 927853678659469366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 1022431474957811738) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 101165002326036) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 14765162516) (lf 1138821)) (node (lf 7046832169) (lf 927828392173748254) (lf 7046832169) (lf 7046832169)) (node (lf 122609439695047) (lf 1135024762163740726) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554371768524) (lf 936839988602601510) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13624270987) (lf 7516553221) (lf 792718200973688858) (lf 13624270987)) (node (lf 12550824099) (lf 1135009369000722476) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854576788) (lf 9298086866831360507980) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147495) (lf 81373255860236) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556974613) (lf 1135019265209892940) (lf 120960238354464) (lf 3556974613)) (node (lf 69823216705591) (lf 837765195719196718) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 1135024762163953750) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204511707358) (lf 14899314700) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 18144022421519) (lf 139646903238768) (lf 14899675192) (lf 18144022421519)) (node (lf 7047094345) (lf 1008918473160097844) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1022435872064864268) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 675621312126959636) (lf 3211577) (lf 3211577)))) (node (node (node (lf 172037) (lf 3375481) (lf 972859988789952534) (lf 172037)) (node (lf 3959775267) (lf 1008893185466564638) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192781) (lf 1135032458745249846) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 15235252284) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723237347941498886) (lf 95666438012974) (lf 107762474844186) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 14362001452) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 8486529206778466173004) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440164409) (lf 8559982881516640485388) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1253401) (lf 1135024762768031830) (lf 7231952429390097743908) (lf 1253401)) (node (lf 1597507) (lf 927837188266770478) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 15435956326) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 999881590177972238) (lf 3162383) (lf 3162383))) (node (node (lf 122056462221454) (lf 783713200205316126) (lf 122059078811710) (lf 122056462221454)) (node (lf 13758980291) (lf 1144031961552699444) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 1130488178797658132) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260741) (lf 738671705165398036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335879) (lf 3383707) (lf 972859988790198294) (lf 335879)) (node (lf 90673421238057828838834188) (lf 918829986595848236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 941365585509941392) (lf 8265069188806141919290) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 13959454800) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 8926396468) (lf 828753594659684384) (lf 1140973581)) (node (lf 16711622809) (lf 1144037459110920236) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 13825343566) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 7231862344203410636812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139161) (lf 16912449541) (lf 936839987327385638) (lf 14564139161)) (node (lf 15369543875) (lf 8412724199592309817390) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 1135030259722092640) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 9529720846) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 86868935213086) (lf 14899773508) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 1144040757645852724) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 1130506870629826582) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 990882087907393556) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 95666437472300) (lf 792718200034033690) (lf 1253521)) (node (lf 1071953480082866342) (lf 102258474139692) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832787605) (lf 1008908578629353530) (lf 14832787605) (lf 14832787605)) (node (lf 9224480056518695862450) (lf 7674485122781442850828) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 936845489248256140) (lf 1008908580038639674) (lf 114354578505760) (lf 936845489248256140)) (node (lf 1548349) (lf 1135002771930906670) (lf 1548349) (lf 1548349)) (node (lf 16711950553) (lf 125358687682646) (lf 16711950553) (lf 16711950553)) (node (lf 139104664395965) (lf 999902480764993548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4093911067) (lf 1035953267547095140) (lf 7674728336952530599984) (lf 4093911067)) (node (lf 127008023044291) (lf 442420) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 1135043453861691504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457327) (lf 122055320649742) (lf 3457327) (lf 3457327))) (node (node (lf 96218610196643) (lf 8264979101420431556638) (lf 1818844) (lf 96218610196643)) (node (lf 8707854107422429315212) (lf 1026932871938015286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 15234973722) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 8560136008302017871892) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 6936669408524805292054) (lf 1138823)) (node (lf 12416524455) (lf 8486466131094915432478) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491791) (lf 917558) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 936845486160740400) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 139646903238700) (lf 8560117997202043240474) (lf 5167521805)) (node (lf 33538930286613) (lf 13690830892) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254343) (lf 9298122895628379537484) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800663) (lf 7969669056758351577100) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 1008919575289135182) (lf 14899970080) (lf 30238650343447)) (node (lf 34638307647519) (lf 112161863598126) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699514015) (lf 9372081014206750490710) (lf 140202699514015) (lf 140202699514015)) (node (lf 3416479) (lf 666610814337318926) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 86864908615710) (lf 108864268189756) (lf 34636696870935)) (node (lf 14564270279) (lf 1135019264605519924) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 15234859020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 82473304375316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3473785) (lf 6936714444521079078934) (lf 1220741)) (node (lf 11745452171) (lf 1026907583976079390) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 139646433361974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 14898978878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938927759) (lf 1144009971319816199) (lf 122060555894810) (lf 96217938927759)) (node (lf 93696104703966975552176150) (lf 1117010363385823276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 1035940071998275660) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164312) (lf 792710503452639244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 15301640197) (lf 936838887815757860) (lf 5972893719)) (node (lf 13624713411) (lf 8412679163596036030510) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 16643981424) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 7674539167076483022862) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793625) (lf 8264925058224903012382) (lf 13959299134) (lf 53328528793625)) (node (lf 927853687049044106) (lf 917556) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 1130506870495608852) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227975) (lf 846758097832902676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335877) (lf 3506559) (lf 10066837526) (lf 335877)) (node (lf 26941189349391) (lf 1008901980485435436) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 117660227125306) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1044959922616074328) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 113254932594695) (lf 828759092217905184) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 138546787516460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438467608) (lf 8412724217184495861838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 6789194529629104635916) (lf 1024123) (lf 1024123))) (node (node (lf 3959644179) (lf 17046683653) (lf 114360350015526) (lf 3959644179)) (node (lf 8412634141899923931268) (lf 1026916380069101614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 9298194966416557129828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7674593210272011567118) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 837756396002263070) (lf 14765572166) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 918836583665713206) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941731) (lf 16845553686) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 747678906165018644) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646745) (lf 8925921324) (lf 936833390257373210) (lf 1646745)) (node (lf 1450033) (lf 442412) (lf 1450033) (lf 1450033)) (node (lf 16443449541) (lf 9150611983537613340730) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 666609712812425228) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570224147) (lf 1135009369000722437) (lf 127550328651808) (lf 5570224147)) (node (lf 4094124077) (lf 11677384750) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930329) (lf 138552827412566) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054572732) (lf 122055186432012) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214764557) (lf 1117018059967332357) (lf 118759067680816) (lf 2214764557)) (node (lf 8486466154191170060422) (lf 138546787041332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 1022399588180606988) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 107761669537806) (lf 3244337) (lf 3244337))) (node (node (lf 1035920284480454790) (lf 7600977379558972555294) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 43435743043599) (lf 1135019264605519926) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 138001326243872) (lf 8389533805) (lf 8389533805)) (node (lf 3539301) (lf 972858889278570516) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p30864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bea986c46509251b76345930c8db71b6c32d86dca65305cc0bf8eb4a64f05440a786d689ff13fc2a253258d1611d433b5015a02a05fc7885323803e00840b453218d1613ec36952398dbe48e242ac85710aa1c3a98fc87f10ee0c4c44052cf8a96189c352931e8a6f14dc424d2cf10914c7e0f7857ca4bf1b7c92f50778286496a3cec03f008641da393c7270f391bd636f878b0f62214c37a531d8a921fdc3c1855f054e165c16186d4a6371a0430286ef8dbe1bba3b5c8270ed5483689e8ff90542461a83bc4f7091d41d60bc8de09f7741dc7dd81791d7d1bc636f86f09f7308d49064ebda0ea3af40bc8fb8a1273f340bc8ece9fbb424c7ee817321ad4c667e693179d9e05e484352d783ba44ca92fc6ef24be4b5a3e8c8270fa14c568018f0102fe43fa761ceaf1d8605e483d4eaf82e605fc7575239a4721e72255c4ab0ced4c4e14d86768ffb1b8c11a831305bd1fee15387898ffa209c3c447698ff620f43b452318eee1e8a402d2310cb1081e1038e1a8f9f201441e87cea62313ac264530f904e1ff2986c4f709251f660e287d9103a1d62396c8350e5a0192977d2ef00c94c2e3fd883d10994c260a78082a60f12bc25b81b690871f8c3a0c8430e8120b6425882d0cb14bde97b87448e7f211439f530585fa2a42981ca7505fa2a62980c39109c94bfe07d8124a5fb054409652fb86fe10aa3c7c83d0f1d4be6342882f907a20bc32c478590961e123f2c8350fc91cde4218736a5ef20d43ab4735908a1cd24a1c9431282020a97ac8070f111e36908878ca5e71394397c0650e5e1f9a977d2ef0e594bc63f292ef906a1f5a976c04d04f91d7641a875c9313261c4c48082892f03bc041416d82ae020a0b5c16d004a05aa247c48f0cc2125a975c343067a1232974c299052e0eda91bc6e7246d4b9e37386af0c5e1c4a972c6e3062e1fca964c6a7259149863729260a5734ae438947dd907a1f7240ac61f0862176c40a84008fa71fd43e952e3a3ae156c8a452e181ea020a96fc7b10f4d4b763c88807904e201a96dc51724054996371831724c94b663718295062a0b7a96bc8550f3a1c2637087090ca60b7a96ad229108d4b4e321827f04ed4b463e392cf90961fba933c54b24cd4b3634e86230e0d4b2e07680cca593048416052c786ce15ea962c1ab012605a2961c60f0142489a960c3b507dd4afe1d380828e9b210c3a652bd8e5e019295dc2270b8d205640a884b0f991e6e3f5879a8e2f1ba438b47278e4e1d9295cc66905d94ade30e8706902f205c2ed47118d621c4238fc71f10914ad62188646a5671ba411e82f0a56308f42fc52af8192109a956c35d07dd1c36370870ca43f1ba490f47f38d421c2a391c7230fe54aae0848168a553042409a52898c3a4a22953c1ef22b14a9628591f6a5471a3c24852798c1a49e2950c46708d200c2268c6e90e310bd637482f483ef07dc13e44cb89a2199c265529f8c561b8435083210e114a761de83bb00614a6e370869d0c461c222bfc54b0afd4a662a9863106f21acc2ca48138aa6155c0fe43b98e4e204c2ed43b787720edc0185297805a05a294ac5990af94a4e936885aa52315542ab8030a51f1a7c38347c9904e1f22946c5070c2a1c02945c60308620ec405083cea5131a8438352878c864a16424884b10414a0e8ff881e8ee3180c93486430ee2215c40f52818c3a49fe3708708a4fb184c2fc527b8aa21a34308856aa4f31bcc93bc84724eb1c9c42a8706a4e74404938d00502fe3c0a937c0c90f3f08f413c47798502191a390d25f10a90ffe2a5879f0f461c7c39087731006205c135857f07fe176a392c7250ef149b641e8804a4d708d4134526984620a041345205a40a176a933c3670afd499614a82dea4c708d414a82e68e0f1b8438352618a0a1a3c37d525f90ae211a3bbc8270eed49760fd863303fd496e16880650f321cbe40e872e8b070cf41be427180a2160c13881fc83cb010410d81e4820f041c0828676a21f12a42588676a21b44348878389222944361c583952219496601f81530105495e2c483a1249907960e581e4a4ab184c2e1524d80a24932929c051043e020a928c1030235077e00680010422077a927c10302a6046a926c1ff005e0dfa260c4c1097619da925c39d081a116a924c0530742020a923d1270c7e446a922c5530dce1abc33b40a7807a029a3adc8450eb549060289240a487086c02881cb03fd49060ff801b010548fe028821d0401001e0078007000201941b487290f77210c3dd523d8dce1aa491b523b889e020a3a9c79f10961d4a91cc727108e1bd291bc6370e25069618c80b103491bf637286110d1a1bf291ac2d505ae020a387c6e10d420c8c38752338756020a918c82f107a1e82917c4f70a8148b63e585db0e462062915c639085548a642b879c88b34864298445388a601ec22c5227885e0ec41e75225885e14d2907c60f241d488e374830f0dfa179417652218aa215a290fc2ef05e2198c2f28702a43b1d1441a8738a4370e943695219a3fe1fb237fc6e50dfd485e2a8835d0ae14856341860d060e1bba909c8592423212c3cf520f8142095a906c29105bd482e37286fca41310bc2985207874e171a3eac73710861f52902c84b1029480e3738716a4030a5c0ff51ff90ae21528fec0a1031117061d88367080116fe2df80810b81) (ReplayFast.packedGroup 6 0x23c05341898e9e06229f0c37908414d8e2db9362a7bf1abc31787188fdf1fbc3f6871f23fe1bb42e58706a7bb165c36953db804e0a6a9ecc6d327af11e491053d58b2e0d842c653d38e421bba9e8c6330b194f3e34386ab0b6e184498e856b05aa4f360e781e2a7970cf41bd5371a6ce10bc9a888508a0f141c9b853c98c5e1abc1cf83ad0b194f1e31786af0b2a163411085c8a78b119424653c38322417a05ec23f017a09e29e0d11b22260ff47ab53bf83a64ef611081faa7774d541af84932773054c9bf53b78cee133c0859398a76b0c2437753b386921ebc03253b18c221a3437d53af8cfa15729d6c09708494eae41886bf2753200441b53a7a23a444c250903c8ad316ec2b453a18d5a13c4040807f00f61a2c232932124920e9c9d052798c2249e29d2c09301954e8e343931d075a1b5a9d0c493099e0404096539f8e3e20e29ced3910da54e6e0849399829e04b29cbc44d0a894e5695c802d06f94e4e21791eca72308b42e1538f8cfa166c360538d845a171a9c5c50509214e2613c827b047607fa3c0c7810e554e1e0a9811aa70b08f4176483583ba20d29c1c09301a54d8e3099362a70315441ae849326ff041c08d537da24e447435e90ec850b1cac3c08284908b21148fd537b8c1a1bba9bcc35d0919049e09393778e821c729bac691244149e6346922089e71ab403e84f30db649e436b52ad888e0ed4309850325594dce30992aca6e3185437d536f81264b2a9b6c09301994dae144828701054da631b9202a3fb06f48fe53678c161bb29b2c6130d224d8e1ae9220a6c31ac491b45c1885e17029afc30f0df94d763089260a6b716fc2cd91faa6b303bc06853578c2a482a388c6350e214d5630a85090df54d4e2578500a6a31c8c298534fa18a0644837534d9eae066479c5339844607aa98ec6870da94bfe11585c2a58f042409652b989961324236812ca4f31a242e1526989ae1afa173c23505cd498e11181e2a3bb08ac2e35161832e44927dcc6a91d5f18d438c485781da0342211c5eb0845212e8b0857523b921168cb86bd23e520f619e837e9077051c92d48358d0a4c721ffc62d07fd20561d88814812f013404b43bd803e0ef2419c6df24f11dc614087708ad315442b448318d464b1a415c6e72571170631285c088170f5c20548278a964ce2412c1811d5d20763718fb89037011c97f480f8c4249a20fbc23b03ed203618992628fe71b843f942e38dc60b8a2aec5490ab915ee2a5857a83c300e40f0434b80760d2a1a4c03b06910d3601d834c814700d40514127808e049a092c047024904a602381288247011c0914119806e0462059c045016502de02280b6816b011405a40b9808a02e20f9c04903e507d602481f483e301240f8434f80760d3a1b5c04b06d50db6025836c86d3012c1b4436f80960dba385c6e10e1515f62a5857c8ecf212c3b347c790961f1a3fcc84b0ff11cce42b87329003215c40047b7903a1eda3b0c81d0ec11fd640e880e8e77207439d47c1903a1f023dfc83510191d7e41a875e8e8b20d43a247b1906a1efa3c9c7b10f251e2e3d8878a8edf1ec43b747518f621d423f0c7f50fc11f2e3fa87ca8e9f1fd43a74817904e205a408c82710491ee641e883a8f0f20f43c347af8f5e1ee23f5c7af10211fa63d787e88fb71ebc3ed47c38f5e1f0a3d6c7eb0f591ea63f587a88f031fac3c047638fd61d8a38dc8450e351ed642287b48cb320cc32c481990621962399c82b0cb1176e40d85da8e6320642ed40658e660192395c73100c91ca639580648e3b1ca403240158e3a005238dc71b00291e9e3d387b110c249fa94ac61b0a964a5216fc6e305bd0b9e37182e685c31b8c17042e58dc60b92376c6df0dd91bce36f86f28abf15242af45618a92158299bc04d266d4bf602792fca597013496547178c6e1c5a388c6e70e2109c610e8270a4bb014492e534b81e2029a2c1c0530b0549be31c926ea553013c954528d8dca4a329a4c629251d493e01f924ea4af088492b5251807e49429a3c08d014d07ee02881fa83fb01440fe41ff80a207fa101c05104050dfe029837e8707014c1c1437d80a60df21bdc05306f50e0602983808e2b1b9c38a47138dce1c4a38cc6e70e3108060288200a403014490040ab807a02aa0ebc55703ad0d162aa8344823700fc08d40cf809a033a069c04d01a516562a98594825f013c0974131809e04c209ac04f026904ce027813281a3013406840cb809a032a066c04d019902a601e80a8815b00f4056412d809e04b22b5c5510ad515be2a8856e8b27154c2c945918aa616422c7c5530b1d16362a9858c83c701040f141eb808207aa0f3c04103cd07a602081e886bf010c1af42ed8dd20bb2177c6e905dd0bc637482f085e71ba417952158dbe48522b6c5510ad915c62a885708e071b9438147018dca1c0237dc6e50df54cce36f9332902701444095345849a092476d40978196025404b85f8a6873e3c0c990c6a6830dfc2aa83430ced407674c8f9102f2407299fc46b08da00c299ed0f5234614bc8d2533b805a00941df440b881614ec22a53398c4615f299bc09701994cd630481dd04a54cce3708d48a6631a2c27e86d6a4373dec131915a8ad31a2490d8568a65f42640ba8ee6a65b3fbc0b990a0a6571ab434592fb89d61b5a5b2c62b0c462d921dec029077a)) (q (ReplayFast.packedGroup 6 0x536633e94d8aa4f1aa4389552581ea0cc2a07d40f10b549d6350927e906f49d441b5523844a07aaa90c49307d21242a8fd3d30e0d20c62a5883089a318d428f84d0aa3b1bb4a8dd39f0d7d54663588714aa2f048481c53ab8c3e152c2cf93aaaa2b053c09955139002211aa88c84f10221902a87c077025954361bc86b30991542e21685970c8154262d386beaa0f1a3c90547018a121c02a82c08d05e1540e1b39062aa031a2c9aa52178d22485aa7fc6bf275215eaa7ed27f0baa0b7aa7dc6c110471ee441154f98d66163240cc1dd10324c3c2af54f78a263ee2a7ac22703d553ce246848f0cce11a4a78d3870dad53be33384670da653b61d3835ea9d7187430084370c8153a611982dea9cf165c9b254e38c3a1a542d394e2a9cb1a3c37f54e3a99649faa70c5ff0de55356a6a885ca9bf0bdc37954dd8ff22082a3fd47f10b5536e2d3855f29ae1b02a6cc5a70ab9535e3fc883890531dbc41454d59022190aa69c48d0cce1b62a68c5ff0dd9533e34182fd0ddd53362ff93b4a9974a0c32054c9a59e07bc405879305810436085810d0d971b2c36286768d9f053c36786c9298f04c4a62c10d021619daa61c08b01d6029aa60c01300160ff405a8369297f1f0c39e48098bba17ac1f943f98b8620242e443f187f2178c1f854bd87da0f6c2fc48bf852e090417948a7829e087c16c45858b0a12d41bf474b8056009c0b744298f861d2a211c4230851228e45f88a7062e228aa5dc52f23e552e62e394b780fa1402a5ac0f508b952ce03b85009097212c8fa54b187c61172a57c0f308b552b6091801103e152ae1d08380a953196c333849087eb17742f583f4a94f18fc8fd54a5810201e422d54a38b320d2a97ec10925f94a1e2ff9286a9430e34396549f87b20f942fc549d845a0eb436885c8a93711c423f8676821f043c04682e902dd52660878676a92f073c0f35495896e04c2a49c6d105b1524620684c306f5523e04680a8a91b02640b440b7810e02daa45c08b01d60332384c8170f462174384464f8c9e1954a44d27f290f484c16f548581e602a2a41c22303cd4a1e94386eca8db4a74a365481832e04eca3d80fd0e721d1409252bf80864afaa3fc7b90d8151f6985855ca8f7022405a5479806e00ec01c8fd4a8ef0e5472a483d873620f2a3ac7b910b551ce18594718c1a1bcaa37c7210de551b631885f8a8d702340b447e181d602b2387c70f0fc2350c1878c1f0646466ca34cbbf060a2b2a387cd41031e1c3aa33c62b24fd1f869fd87e09e9b06747a654658f0e0aa2a31c2f5053204d264ec42f1939518610992bc8fc3063c3f0545f847a48dc33482f4a8bb19ec378545b85de0bc433485ed0e25516611e82f4a8a74af4a295457979635340ee8ad2a8ab1a5438554538fce1382a28c60b0de5513e084812ea89b31642178c4ca89717b417a544989aa4f72a23c1d9068e15c2a22c6950e2d510e3f98c1ea88302841e8543f8c621acc1bc858ca87b0eb42e4543b83ba1a142af47f386461fcaa1cc28f105d50de17e881ca7f70c3c9fc93fb241550d634b882ea867119433b543183ba0a9aa10c60b284150be35484f70da550b65ce842f174d50ae38f86eea6df0ba433b45db81620ec413587250bb51c5e37687210e151c3e3878a2d183e1c5c6a1832323911c5e516936f063e1c5c5a7536fa84e34fc34d8bbf15960a3c1629215109a1e3c90182bb0c6a4dba9f0c3b50c624f82a13c6a90e294a9e18f92a6a76f18dc38c48558c1a1bb2387c70f1a81202635585948e1f20243f093b70a72307c5168d4319f60c8c350870f1a7e19ec38588590e3e509c376470f82421a841918bbf051e1c3c3c782bd0586140c3458ca90dae182c35593b51a6e211c31188548e1f213442d93b50b961c3aa14c62b16c5502e9b5827890131f849db8c1f0a1a28b46a18d4119ae202442c871f2816509e30585031951502e5df93b58d064ed2404c6290e1d1f869db850f0a26350460f8cfb0fc231b4a058a2c8fc31a9c516812119ae4b9c69b862506ce4dbc2bf88031012202c38f87e10f26129c3258657057e0b0c281832f19520bdc30586eea6df4b9c69b81ed03de2d3c31b9237047a19a413e827726de0bd2a12c60d0616094a9dbd3b71459508e0a6812ca76f35049db8c1f1a860c8c3f988590e3e504c5df54218c1a2a92a0fd293259d5076359858ea5bb1a940f792cf25ba0aeaa0dc54b0d4a20baa0cc315190d4e8603a93a0a82f090c17854158b2e163aa09c30928231a0c378540f8f721b0a399c733108d4ede9db8a2ca81b1cb439c54098cf64d9a9dbcc1f0a1635049db940918da502e0b5831502ba42d2a04cd3f0cf64b9c69b869728120bdc3788bbf109a0b143dc86c1271e165c9b28d2ea8134fdc5a7831f177e0c248cd42e1852a0b82a03c1510265501618f8315162d500ea008bd905f63212a00c30906062e329ffc3b50a454ff610f8200a76f4b9c37386a90d161c4c2f386350a464cac23284eb05ae0b549db86d327020e842e153fb8bba179441553f98cb6198c38985ed05d94fde31b823d10554fd69fa8309060a2b7a9facbd9061629ca9f9c07b06bd4fc6348835ea7df119424853ed80ee11729f5c15d05c10b8e11982e2a7d318e42fc52ef872e0864220d2ef08814f9e42c871f0dd94f9630286810dd9034e04a80d2a7c7) (ReplayFast.packedGroup 6 0x576e28a9396a71f1a5c9c755d582a25752a49c22d292516261108588a9b317f4a6c555183565542418c625106116161d68584816f035c05b54218bfe50829b1c68926c5209e34e8826903704e440d480d8dc6203204ac0ed012901560228054aa7303aca9c47018c2a1c029e5c39b2795160e1cd8582abb318e4064827c8f4f0c5c3d39264a7cf08cc18b82de8b9f4f9c93a45cb8b96173ca44416d845205b2aebc22b0b911ede09f833909420d343db84e0abab12e409855d381e602b2ae8c6910add573e1ce840d0701573616c86ad0261572601d804b027e57240d18e7d0e721d1c059800b2aa9572e3598592ab93011c09f872cab8f1a242b555c58a06149aae1c0ef082a57060d5936cab7f13bc26555bd8c721092addc14b0d7a1392adcc0f1268d56de07693a48fab1f5421f55b581e60f8ca4755b3a78e16faad8c0ef019d48ce1159232ab5f026c04c85f88f1b03d4115828a88ab1054077845485830a54160878d05bd5626ac48348ab5b09b4ad5c0ed012d56a61d883c8ab4f4a1432355a58d0e141aac6c6610cce1b5aab0c39d06f952ceab080fd2b1909ee03d94b284eb09ec2f68274897f184425f55a38d06547aad0d2910d160cf433b82970061567e427930f0ac15676250919eab3719eca8f44e3a57a1f9c271549982225262accc5bf242f184c90b55978c2615aaacac3932579564e1cf808281130224ab24d4d9a9a34daac8c41501de0332ac7c2a105a5563690e8122ab17009405355898f6e137aa49c157292516262c481feab0f4bdc0e2558587420dfaac1c3e90151560631b92e72a6e09daabfc22d010555f609e821902460b44abdc79b0e9155e604380d7016955de1cf837aaaeb042409855738c6a480aa50c04b294155c600c8021010555be0e7829aaadb005c00f8082aa6306a4a98433f867e0d7a083c11b0d16041aab5c04b06724ecaab4c6310b1d559e088816eaab7023c04885f8aa6312ccaad421b843654c2ab2c3fd0169558e13180b2aac30674a3d555f867215d41b5555d8a0a5392aadc151289d55661c3833906d21ef61a487b50f791c4633d86ee8a331464388426d84da09cc2fc55578352513aaaac4a10249096612580a284a309442e782588acb15940f255538e561e6c16741f580920e342ba872b0ec607d2aa8c41d26d9553e23284eb0d16124aaa6c7c1257a00141b448d381ca234a04ac09504da033a919c0f52465552e13781fd004e033a73ec03b07224af2412c8251cfa05dc7444d8d9b1a060c0bb8d809bbb12846ee554981264a42a40c0d92901551e6f8852f1bdd36ae06c8daaaa8304e407d81229c2316646604207aa82081c7084de781d6022c0654d8d9bce05d46c654838aa2155ca415545874a550e284835eaa83084c1068e0aaa7f037c0738d9480cf007c03380a8aa7b39542978e5eaa73022c0674e05873e3812a99cdc50a5e370a700ce0102e637ba6d9cdc1094236caa71c5fd29c552c63a787a49087049442184dea9230534a4854958e6e02ca453c5510aae229a6a6c59b0b3e35323c1d2290f05493601280a89f0304ec0924f6d804a046a7aec6650ce2154c2aa84cf099a10341be4e5d9cde398435e8e309c9315442ab822703cd38162a98555095e0dfa6f9ce611cb214bc7034ddb87ba37361d1835e8feb00fc3fa4dc78a3e14741d494b308b50d3e03287af069d36c62a8855300da01ac2e14d999c0a36640bf81751b8e54a46f948d981e652c2469c72d2a711e063c08282914f08940f342939c9239742508dda822b045414982a88feb040c04692908e5f15442a9870380fe01f42e146cf9b3e16d60bf8dcc8b170eac263c0f508b512fe34687028917187434a927e80ab011c02a8f3880b31cbc26f40578bba179413c40559b6236bc02580491f023d8c25f85890b16122c02a86d30daa12dc36740559b5e36c40248f6300963e0425f858b0916531402a94951f0d0156263855900923d8c4538f6d1b5e36c40258f81097e162c24594c50b123e3c2b9805900ae1af42da87f50fce54f402a8130898f01247b188a71eda36bc6d8804b1f0212fc2c5848b298a16247c781e51eba131c7c386bd11b254cc150811b1e51131e0248f631b5e36c40258f81097e162c24594c52929122e0258f8100923d8c25f85891f1e162c6d88daf0cc61a2c34888a703ca3db47ae848b1f0e526c2418f7f098e3ca225fc0491ec6012c7c08db11b5e54fc0ff802b03a6234c25f924d0261234e0258f8100923d8ca9f81ff005652547c392431eba1a2c34888a71eda122c7c783a10b89122e348868b11a61af47bf88d909160a84794549582a25252a9fc0491ec6490c7ae804b1f02020403e953f1f0e12dc1bf802d026154fe0248f63043e3db41108f8f00fa135435e86db11b20a8479494918202046a02ac05500b205447ab8f8729221392a9ec04b1f02015402c8499096e13847c3553b88d204c2469c6bd0ab6260a3dbc7b70fcd131e150855b11a512fe25f84c70ced54e63ab81c4a49b01fc03e924caa6f087c0ff553582020534098549180963e04296852f1f0a3e341ce9491098600b40988077249554ce0a6814f1e520a847b655318396078a9aac68f26a954be10e822b0b2554b614b824105d954ae2ca93bd0b1944ee2b88227244144a621b8433163540fe89d9129057240faa94c15524a1))) (q (q (ReplayFast.packedGroup 6 0x1a3cb8482c52b920aa415386c30b2e044c0ec84d50922124c37c8509068e5a5c2e98acb2bee2b1a2e9c69b052a0c5c2e582332d5e4f9c0ee87a70f4632e42e987c928815c2653793e72e0f4b7c43092e4ae0b10cc29847a584661e92b81d3e7159d5c06a498332addf18a493f56ed852a0c5c2e586ef2dda5bbab7fcff91f9a05dc0c18fb5291e3a5ab7ed6f906691e9630e87a6831306243d256fb8d6618cc2c756f980f201dc16c56f78bda54aab7ac17d1d9d525617f8ace8ef7216490896df159d02761d8843125164ad432083cf042e165c04f809d29f20a0c1b0877b292a100ab79c3052de308c41408254ac2f08d417f80a105020b7c3939616addf172c9e956ed908e175491492648ee3167c0f78770a9f318cca7c56eb8e424f9296ac30125a95ba63c382a6adcf0b149d445db863e152c2ed5163a38e41ac15c9162adcb01dc145437386e60d12b71c61d0c52338ab70c04f009a06baa32d46510995abeb57848aadbf0bfc9f356dd84661e9ab6dc1ef0f421e3c15d56d98b3e1a6c93687b90afa0acc36053d5876219049ea8400817f01e405f9388ac23531409a47dfac221f7ab6bc27504424e22b6ac14f02615b4e11a96aa8bb707bc2ed56d18dc608ccb1fc3b12c7d5b3e0f7857cad9b1a5495b56cb8c3a4a3ab64c6090e615b1ead7816e8cab0bfc11986030ca95b162a985bf1cdd5b0e2fe828128761da63b49334ad830a4415656bf84fe0b0c199478983ba50ec3c482ac8f070a4411981dd05ca1e0c1564fd183ba0c147e856bd85221a54a4456bb82e6404aa44c31b0c5608d4a4456b985025352b5bc6030c022a82b5ac5f704f1206634a86e10a92169c40c56b385ca5ac691487f6ad5f216490894e8ad5b1d540e256ab8c5a0ec41dc56a98e261c5431a8522ad4f03240db56a587624812b51c60d29915a86a9c81b4ad3f166ca1d569d8c4615faa33c31b28cd5a6e2d38d4a8e670a4439994ceaa970874aa55699843a0a2ab49d693172d5a5e346856aad2b02847735693979610c45d256918d6219da96ac23325a95a3e8ff876482030534080568d83de15fa2e8c6e10ba15a2e88e9069032242f232cc61d0bfe4f4a2ebc7a10bad17462e88659105e4b7c2ebc85b29f917462eb85d0ad131874a645687836e06cc04980ce83eb07d48f05685899a132c235837cad071b9c31b92b0ad031a342b8567fa246405c0bf8f14acfb147438a567b85d617e2b3cc3b507e559de9bb8124aceb147c7575673ab5e1eb2753c1851d4d59c6317858cab5348b4ad4566b8d6218dcb35566f8c2215c2b36c51f27bd59ae28e8718acd3010c0208570accf1ac4264566582260aa2a1ac54b2869598e3c58852acc3530c21246558caa0b92b1bc5152c6d597e3449612acbb165c1a39220ac6f111cb1b565b8cc619a436c56598c26571ab2bc05100a61652b2ac1f10ec21d1a6bbc61b1aed15f630d859f0d2e15f2b29d36d04f159462cf86970d81593e309856cac9b200432156418a965902926c077249900563b18014a62700b40179312ac9710c4ad45649a4da4b3a41fc83f100e20c2b23c54b0c4a205a1aac02f06aa584ab22c61f2c8920a641486468f5b52640b747498f5a1d22b22c4310c815376a6e8640ac87087c13a56418d4620ba32ac655102d50e634d943884ab028430782549fe73fcc77a817f21e158fe3078816ac7b061487852b58c3e4ad2b1dc1ef275135de2cf86429ac735dc6b1859b1ad935c62d38d70a9b717f4a6d5639aab602a2b1bc3b5255d58d607880acac6717742f583eeac630e9c2e4562f8c42190a94bc029252d58b6aad934aac57014c1bb8030ac5303cc9a34d758b3235d2400c801103d589e13b82750c724db29d6c5ed0be217dc9d656258b3e3582b11c63303f2075ca7a858eac43013c02681b6ac3f09dc965827cac3b0a5cafa82f4ac3744ec2e39220ac3301ec03c85c703c615aa9d4c6970c36167c2be93a90d81585e3018254a40f15ac9038570ac2b145406481b4ac2715c489d81e2ac23201c2bf52af8c724abab07c08d015558361dc881eac1718cc359858f0b2a08b41d085c8ac131ddc3c85607a282093c7815605a61e20442af82490c854b662cb864282030404097523b88a248ea96ac6ef25aa4b62b01c5a72c0351fc24554d58c3a17f424585a729a957fe1189334abfb181c2a481dd04620c141dc8765241d57ee2cd92ceabf30e841bd55f78d0a169cae455f5804e00ac0b455f38bba196c38955f186620cbc13f82c329f753ec32155ef8c121a142d395c929ae50ea769c0a1060a3b4aa82c0ab011e5412af6c5a706425724af5d475091557a6183823105024854af3d3350ede214a9e9d3d324fd5796a6792d5286d578e2cc92ceabc30a4417d93eaa9d30a4417c94e8abbf0b0c19655c9858a1a6c36045db8c5a176aacdc38b2b9151b62a9946ca7031a449c045cf8bfe173aac4c3912b1155ae1c3956a83eb08340fa554d80965532a77c47129dd4eae35193aaa683014c9a048158c0220523d3c6a10f4d1ede1c587b6a9670674a5954c98d2a566aa60c0dd2981508e0809422a9730eb4a5c464f8d4a53222e8c5d10c9d13ce03f84f28ee318843b853e7852a4f9aaeec61d24e957360a795ccab770e64add408981ba022212cc0e104b1559606e9564aabf0e4caaf5555827e5552aa5c0ed2a95) (ReplayFast.packedGroup 6 0x1e42e15625886e2b5a6b9c5530aaa5e726b4c5531ad2169c2cc8d729ad315442a996251ad15f4e31f8e26afa3077457057cf83ba384abe6c6d7075a4bfaaa4c1092a915f2e18494c8af930ea422d56c384625b0a9c5c46509ce1a3c9c544978752125ab4ed2cd25265a723b9d0d51d9e092c87147678ece1dcabe3c2310b325b0abe2d12323e214bc8f557c3a2fa450c1258f0ca6ef0e4c9bb57c18b2e565abdbc0cf035d5196a3286eeaeaf13ac36957238b821f3c41856638c1619ec2cf951126cd547633d951ca6a347b48f083fd1f1921069a88840a68718a4bab4eed8b3231aa76ed343224d1e5e95797b72e451d6e28993688e7f0c24a09966305590b4e76e8eed03c3087c0fd411982860b4c3cb873f0eb6046400881e089a7013c02984d2af7f508c26657bd84da025aac9c4a120dd0b8e029959283130bfc050818905c55826964960904d50b8e17f82e2af132164908885b0f0e21743b5930f0c1208cc14882f90d0a0774a1d926504a60a9cbc482ad0ac20e4c10b9076af770c3caae42698c4e09a292fc62b24bd5ee6114828aae5f08ccb974ef382fe3bcaaefc1931eed49ae189829524d61ff415d827f05ee577a414c6010c420a044148254ad93187c3e596c8af6f0e741bf56db8d3e49fa933c6a324cd48e635296da8b9b211c37943d3a4720b921e5c3d30b9a0f2abdac5530aa21712a43d78f108d497e92f97b50c9a521abdad27f0c92497abd9c30127cd5ec62ff86eea9fb1a84a7e57af8dde193417256c98a921b8c11996c8868316542c783412bf148c61ab869103c6584cae885e30b8e0e841a2426986261ff40f7923104d15eb611682d884830a5c12082f49dd33ba40ba90e4af57414c0cb8f70a4cf189493357a98c3a547abd3c60b27695e960468030af4706cc04981b6af4350fc4f1579fa50a5c72a7fc69906ce1894a7f52698d3249a2bcec3a106f95b4e37196d2af37057417257998c0a51f49f25797aab6029abcad39f0e215e4e2d3862105024a1aaf5c6952bd55e4660282c718a957aeaf59508a9ff166ca7f578fa3fe4a7abc6c32127a55e2e18d94d4af13095c07082528fb31f642225787af0631c2bc2c0a11e295e0e1638c22add75bac9665781885a151abbfc71f27c951d634a96cd28ea54223efc0f1291d1c26370862907621c22170c303062e0b82253c7df094d20163708295100a4992bbec3211841291e2cc8a46aef710e41e980e10c8d5de694f8c14aeef187438657758b3220c2bb9c0f508ad5bb635096ec97d30c845f45771900e15eabb7c65b246d547634b85ff0b3e5472bb6c5ff0afa544c376576b8a2e1c52a3fc69528fe5b3259cc61f0c422ce26b3c59f0b32359abb4c4f72ecf1a2c36b5765ad9a10dc22c57638c6a1082bb0c39f06fd05c6084809302e155fe1d5957eaebf3e340cb906eaebb49842ee92daaeb718d496d4fb98a3e3ee2bacc4330bfe14c442486ecaeaf1a5438357558b2e50eaba9c3ab27215d4638f86f287eb0fd423c8808ae9f119427584cca95b108421280c90a4910263e884088ebf1d143af94acae9b04cc09686ad29895d2e34386faa8671a2ca19574985320bd2ba3c0ab2c1e090c1795745804a01dc08d574381423bc2ba0c3050ff55cfe26b9370add3485418381dd2dd221329f4c23d27d15cf6247846706bd5a7e304969ead8b1544b62563d82fe58f21aac61306a95876120961ca9830e24a6045d38a1a174ab77c69f2ddd5a7634e969ca8771824a1d542f8d1650ba9ddc6692775568602995a0ae7701e42e447fb8c1250ec0ee87fa89bb1374142538f8c12166ca1d94d7271d5ce62cd8d6485c348e41705737ad0e03b40db5015a02a447ab6dc2952db61ff2b38c131004a033a406c5dd24151d4e3579670834b06f40ae880d0ea606921ffc1ef07fd4b5630692d4ae6b048482f572180fe5c82b99c0a11e1d07460e88202ae6318dc96d572f84fe0952b96c31313855cae3089668ae53169cb8e52d1a5a214c2b93c315091552c60ae93eb296247f2b92c727241d027630f809cae47032491555a9876256a2411c5a72a12208cb8e572180ee115ab8fc6b10a1e1c529f5c295062a4faab8ec61f08661902b8dc61b0c815c661898af8ae0f5314096567d868e165c93c565d8d6259f23fec2950ff94ad630092b48baf1e3c2eb490b867a0d7a3bdc42f08a646fa163d2e512160b1c3bd55c98866191aa71c4370c02191aa6cc61d0c812aa63008aa8908704fc42143cd8c8259741e654418ec607ca485c303288117462f583f6891719f414a82c503ba53a417c96e90f410b2633f95c8858f0c5c164848b10ba4c3c2e887012e0e5c6cb8c94e329b210dc01d890b058d5c6e2e886fcae330c5c164848b10b24844b6f8ac6ae0f0c5c164848b10b24844b6f85d12c0755745625447a88e483a164cacb2e0e5b7a163c31709162174987885b0d360a5437185490cfa5354b0194e329b220bc07482c9058e10ec19d93b2ae2f52245a75715837a10dc29a55098cfa5422b89c6231a6d5c462198437191d5c3e21b8b92ae1b0e9424a570b868e1252b81c2ff05f629ca2e8c2f728821744b8192e4ae13135c298570390b2484417b9702ad2f160c24954418d3619ecb764cb98b3e20c22e9c46509ce54322e8c2f70ba219fcb8445d185ee0c5c14a869b0bae1ee43c385d108be)) (q (ReplayFast.packedGroup 6 0x1f5e07695c08f63390c6ed848707d2370c6e083fd0fc2368221fce651c86376ca3b87e9131e35d41b58e07029200dc03287db3006367c1f4805925e636f435a84450b3e32fa1b7c039006a5ffa1b5d2911c29001670381491c86376c2a8836f1b5a36f421f87d70fca139472687b1294200141b5859b12ce140c4864dbd8932381c7218ddb1c8e12847298dd9029e555c6f78173090e370a6d6ce431bb6381c6c5c0d51b5654fc045958286df052426f87e30f76362c07380e51b56391c710836f102638626c5c4df0fce4bc4aa68e469aeb390c7328ddb1c0e15442a985550b060e6c41e83fb06be126424383c107d2362ca9f8d749b17399472185510aaa0e6c1af83e9090e376c703852f2a66600c6ca4d7582924bc46ca817f1b85263e70381491c8639946ed85510aa6155472a953d01ce263c2c1839b107a0fec1af849907824bc24c7ce65131e5ce46ce498f9c96012c7038e431cca376c72a80e72a7a0524a3b84871b9600dc4c747e99c8639946ed94771c0e15442aa97f91c1a35d43f48e5f1caa3674a9e80e7090e0fa46e5835f006e0e6c725804b131f01646ee8e4102e637d23f4ce431cca38346ba8e072ff2376ca3b85510aaa121c3f48e2d1c56362c6de852f01ce0fa401b835f073638a40258059094237540b98e411bc91fa67218e651bb6121c4c78e0d1aea199432f86d91c0e5fe4a3b8dad1cca390c2438ddb1c0e38047278dc51b2e039c9f987e902e6551a700ce651c86121c6ed8e070d7a386c29795331b2a4fcc7004e1b9cca390c2438ddb1c0e1fa469380e71b56140c3f08d94931f199432f86d90aa2154c01b8dc50d7a263a6d6ce431cca38346ba86650cbe1b642a88553008a36b435e898317a6264a6d6cd972fe636b23f4ce651c0e390c03287e92b7637146cb817327e637c2706c5510aae081470d82190426079c7064e1b840a154c2ab8e2f041607fc70d4d759cca35d4b9cce071c8605fc2438dca9aeb39947038e431aea05fc2438dbc9aeb5ce470386650cbe1b64bfc8e431cca376ca3b98031aea121c6e24d759c0e037c01a8e430aa2155435e8d271aea121c979804b1b815ce67038e431cca376cb9c817f2a65600e0bf8e06931f263c5e9897eb00308b495f57ff9b0e229c6c547898d0a1e22978c395087e4bc426f408983260222bfec1912fe95fee25080589c2b012c0248e14aff30524bfbc1471c5936ae0738daa9bbb397c6ee8e4a997f15442a98cbf1982169c65b57f581fa210abf9c3e90fc15fc638985249aeb0e6c6ba57ef9c9224ba676cced17a633a2bf6c5510aa64bfabf5c35f074a1242bf4ce5d1a7e5f4e73797d31cb15f9e2f38712afbf084402c57d18c46547abe7c6650bce1c4c29057cd8dae1544bd2c5530b7d5e663409798a7e715442aa808d07d24fccac14e41809e04247205753a846133ab9cce43090e3992b8cc6650ce2013c02984cea5db05541d485008ec3177c97641f1827a0adc0f882d10ec21e62976c65f0df53bb607983e3015935960268d649c83155c2aa803d2f49204e10e826f1025387606580250259383e045934a83e3082c15b81f09c1709f46b582789b6318743118ad897a7166c2cc8d3e96c30134028827c8b8b17147188c251c820acc2a9855717a62d825ebc643250a5ec25e9c5c517ae39bc2f385f10aa2154c5e982770b7e35e633285510aa6197cbe686d49ad7154c2ab821d03fd35a66b480510bce17c49768d698ce636c26b2c03f0aae1554049810300612f6e0ae8a3297af1714332865f0b2e1b546b44bd38aa6155c5b3c22103fd2d861018e1c8b8b171473792910aa2154c5e98b611ade30fc0f788a71aca382a5b0cbd30cbe177c5b0920b252215442ab8d6916ce2dac16a971903ce2f6c64382fd1aca383a5e9cbd30aa2197c2ef8b61241635ac2f886730aa60bb45eb82fd1dda320a5ebce3716c3171473792912b3e0ca45b08e1d17ae39025b3cd6b1af12d862a8855316ce2dac2cc8b60ab3f179c2f8959eae33179c2f88673270a567e19482769ad335a42a885531a7e5ce46b75477a8ee0e641cb8e4ea8ef51dc72f4ddb8aa215546ed4e199caa15d470c4e499c9239ba981c6050d02567c9f252918aa6155ca9b4e499c3a15d47264db18e5e51626b5c5510aa635aa56ece6f1c86156c709472f82ca059c94845c58b8a2b747248db12fae08b439792bf0ce217c4339930306220bd492786dca6072b742ef92609c9339242ef865f24164c0cb8c8e369acb3594be88bdaae331544bef53038be219cc1764d61ae322e4256ec5e715ba17c42a98557045a07fc13b8d61185e15446a78597058619cc2ef865f06522f3c90582ed15ae0a3c3428d5b26061fea6b0c5530aa25d4cbf44bd784c2389a56ece4915ba39242a98557045a07fc2a88bd71c3a384c0f797e716c12f5e2a88c391c922e0470981dd15112b762a885531ac22f5cbe78adcafd317143688df2afbf5f7c70957e795f2077453345c58aa6154411685c52fcb01fc16c56b1a8765ac4a744db99b725f8e0bf81751b695f7e98197df17b94c0e981830706022e42bcad513106141d6bca86c09b7341d46dc57e18cca197c36b4d758a060d7a6b5cd751ad55f7e6b581dd15c52f4e2a8855317a616645eb57dd8c36187c67757db85220bf415357d99c26389c1258d9eafaf15442a997d580f6) (ReplayFast.packedGroup 6 0x235a437c01d007a0104a8088fd061e235c0ee8ed31225206647488e70d42222c00e8043007e553c42391ff256e23a4350884723fe213c3b589312692249497287f30e0e23f443985d524de09fc46b830526692016038806f00e601d492088e90d421c1c96688050c52248a402c8e925ca1fcc966886f11f61fa611e95d88fb7135436942838bfe547a0efc6a1100900ce01e8041008644dc775824b22d5007600e89591116254c33d8033242a232a019c03311d2254c34a884d0f722484360403392a6010402185972ba20a0a00ec95303be01cc03a868d0a0a172400e88990066225200ec1df11d2254c00e860f008600fc282868f092a117c34697bb1282252c46588f50cfa0a4440c40338b4e47e200ec1df007e00f4020804300e601d400e8915242e140c3f48980803b077c4768909007e00f4019801d0082010c0398075242e140c24783f10fb614f422385c912f60dec78b912523f640648eb91e10282037c2d8956a91db077c01f803d0082010c03980750ab2242428187e9891e0fc429e85c925c647ea0efc95303be156414187e891230b1414782a6824f011c09347e992a6077c44588e7119650eca6b82c88eff4824123d2192685077e3bf81df11d21b84037803d0082010c03a87e91a4e260448a86910ae217ec69f845d048e226a3f4c8e90fd225a4346896f12da19ec47688908fd323a43bf81df00de0104021807512821a3434885710bf611743f48917110a244c33d88ed90aa211c8ff96cc8fd31b8401e804100861fa44768995048f187421b8f0d2286474c72b86410786091cb0648ed8d2a00fc021867b281221343dc86bf24d21354249846512551fa644e88992812187421b95108eff077c038806f0082010c03980750b2e57444878969130225ec22e843711da234416c82c5231d077e0ef89530082485c141477d8c52547a3aec59f12ed0a0e4a585a71281077e4a9804100e601d490b85c9129601048a5803f203600f478c935503be1fa46c541df91d2187434a83c104b619ec2ff8d8929a24a1c426824b01c2083c14187b90efe1df4360875d0e6a077c0514d8b80e201cc16c91989b1319ec15182a120e923a647489609af7152497c48f783ba3b4a474c8e911ee48f46bd8d892cea21aa6c4c071007e010c03a865b1b1123de6bd923d12a6247449d8d8b12b2364c021867b008223dcae885710b2e17ec376979f1295364e6c58959247a1a4449d895311ef250448e93e5109e20443029729129523a600c8017031e05a491e88e926c200fc038852d00ea140401e81bd12a624ac26b8fc71d9205e484048e991d2517c0c78019002e05a2474cd7b11ee22446c98d7b247a349c33d92d511d1364e6c98d7b1b1625ba6bdc03f008648dc9b4865b0cce35ec29c84929b2714b44ac8d8ba47a01c401f804300ea1a3c91b8d898cce1ac428084929b0f067481c4d7f8cea12526bdc03f008635d632d8667092932fe83e8f4d2065263e7448fbf02ea3ea24b3c1471fd52406127887a91f323e4346890091e323b434688f09243239c46582c512a5243613e92e703fd1fa647888db058a26621dcc54907721d9499a4769a8760be43b447db807e010c273848e8d1b1a34b9547b181da5a621cdc39b12151cf60b2829928b11ae631f83970509139603c807d1eda029a24fc473090619da222c005068e19c432f849286df199433884cf073a3d72031c06301aa001406f80d906de127ca9f8d7b088a204c6ce8d8909ca364c19c85750d7235fc39e8d8101fa06443d8836d08523e023d8c4e51b2612846cd8d97082a14f4be4473dab86366a35cc0df093e0dbca9f84451b3a03646bd88131b1213946c985750e7a0134aa486b88e7b00142a88553008225dc2ad8d868d73037c24f8d8106de520c24f80df06de03646bd88131b12361c002953f088a36742ad84e51b2615d42a885531b22065451e81ad1b35127e06c849f1b5d139620885530aaa558224fce0f06dd11161d597ec88870ce41b4443facaa048a1b7c0e51c4d0016721800508f239921b5c389257900167218005074e15442a99391000a199432f97cc800b001410287e90aa2155c0f39291040d00167218e65090e00146e28e071c8639940b98df106d64fcc6cb436b800a381c0bf8dc4810b063c9cc40059c0e00142978e431cca376c2a88555010a0dac1af807b02e6551c0bf948f1b290dae7218e651bb6381c29783e902fe3652042ce07000a390c7328ddb090e54ca002c7e91c8639946ed94771aea0dac7038149058615442aa800507820d7c243807f087e02141b780590932110c6be8db31b92555cbf1444386d60524161836f00b201fc0b984991bee05fc6c984a11afe555c6cd40859cca390c6ed94770fd235d42aa8551000a0f04243843f088a0d7c03f807b06d6263c70381490586179c2f793f30fc202a42128025010a110c01b81730e5a01646f68da30e72126425095651ba2063c0974443829215446e08db51b420ff404487390e7a1f9439687db09be139401c89210886127c35c94da888b0dac70381491c86376c6de8dc3006e016221fce431bb6381c6d587e12a7d00167218e651bb6381c6c58e651c86376ca3b87e9131e35d4002836b1c0e0524161843f0f620dbc6cf80650fb605d422284871b8111166ed848707f6370c6da844507fa18fc6d08dc91b76)))) (q (q (q (ReplayFast.packedGroup 6 0x641e08457119600fc02080430772097c169825d0462100c71191771fc644bc70f82a32c7e213c152425d8d1a226412e889c877310c44a542a5808201bc03a80190782115c89788cb007e3f8c1528e1f1c461a3402183c70772481441086ef132a26146cd864488070104132824b227d0b4e00e803f007a006c0208e8f1db23b8c150826305a5097e037801d00e60a2c31683b100ea00641e08457002e033c465868d007e00f402080431efa39dc7ac8f231eca10141e3824b05460a943e6942b1139097630088cb0dbe1a0c37684310c0218b41d8806f00ea00641e0845710e6005c00e80cf003601cc42788470fa2204432386410b2e097c2018da906c25aac3a9825d03fa3d7a12fc4310c02007400d807304be098cb5581fb1c2d01c62fb83f280670a04aff4019806600644cb88cb112a01c44b9889f0d1a00cc4cd85ff003a22f431092152bd2213c4c388110c8e190c21b85971286246244ac033003a22f4140889e80e31a3401980191336007445e88cb00e201bc01e804300e601d444a8919088e0ed41f9889f0c260c1c11892152bce262244ac01900660074037803d00e60a2cb4a889e911717fc435c3132bc9006600c86a90d5e222c4658683003a22c44a5892112a6239cb1d8946803359d428c886b125601c400c8131003a22c4473831f2e69222e3468958910b4e7c164488182fe05cc755475d846a09a2386c70d0eb921fe342943090f7169cb61468d91964d543468941007a0104445890903ba181a439c03312c11e760f792668e1b169c2cd898a87870bfc0ee972529d10a7e14a9616806700cc1e189310c5621ec44d829f0e1a0c3c4b4470d8d0e01bc01e804300ea482c77c919d0c2a22141e291a30f3a117214fc87f078600cc43d889b0d0e24c414f88990bfa1c34439862b007e00f402182f70546482c74b90070c2a156c4428925078a532a43fc03f007a01047ed8edb10fe061489e487f92ee0f0a43dc9310e1a21cc1e1829f03ba25bc6c5487391ae0a0443d470d878601bc00e8073051600f4020887310f644cc773824f22de0c3c38688c090e701bc00e807305160f0c01f804110e644cc7f282a322de0c3c98f917490e724c41e1829f00de0074039828b00824b5a14fc06f003a01cc145868d007e00f44bd8895050209367f28ee702fe438a019c3c30d1a24c400e807100de00f402080730d6a0a7c16c828b10e60c3c019897b112a234414082c522d244b41278ede806724c433e8033049a0a04af6887a849b01cc03886b505b200f402088d7113207741629135049a3b42019c06f003a01cc1458931253e216c3dc80710d6a0b64190869529aa235c44c82c500650a7e14f83c3122624c4315869500e601d434686b50b920c3c43f806f003a0a2c47788f1007a010433e85fd0b4e44c4a7d8ee522da0a74480487f91de24c4140887e853f01cc03a83c30d1a1ad42e486951262244c01f804111fa236c14088e9110221ec33e85a7063625b4b00829d053e3f6247ec695126223f446b88f985f625b246dc9311226007403780730516236c474978b1101236e039807507861a3435a85c91262244c46d88f911a20c6cb5748db8082169ca6a91310636077446048739262244c19082c711fa2204b5c88f8878721cc1e1801d00de0104039828b226521ce489899510e624c21e1c913132a24c41e18873850222721e1c91311b6244c44e899912262654498862b0dc20074037803d008601cc118860303ba0a2c4c291791dce38943448d9310e6208448b83c3240926664898995126218ac01f80410086266434a8d971fca365444e88db0cfe0a840ee94fb130a366e2cb95d09b2f01bc00e80730515365648989950c0622726c9c041008659a42b785fb25b1362e020913d12ef0c3c01e80411db600fc7ed8019002e05e40b7909092df00f4020934492db0a44a4440338cfa0104019912d0ab61b02386c931063618ac3868859242220744654969910208d43d3887e92870104021964e924b00744928876922b0c6c48a493b886e479a49bc43723d524c600e88b0924b4a7c43f49238d3e547a48ac23524bd244e473801d1162232c94f88590e3e485444548fba56e23d639094d08b9f187419185ce91d32274346889490e7010402186130ae1206630e86428c0f028476d401d80e201bc03980750c0e239c00e868d12851e76282879c900b09fc937401d80e2010c00e803f2a9e1a2c30388e900de01040398075100a24dc4c295d10ae2165c2db89950bba17942fd92410c3a09dc13f8643103e47fc94748059116181c40c887310b2010c00e8041100a25ec2db95d090e71c7c43948198c0e206418588e90c3a183400e868b00e201bc020804300e601d446895d10b6e15c42cb92410bba1794969886faea2208240cc8e90c3a183435083072b45181e40c8607003a1e7428293e512b1181e40c88e7127621bc42e885f0f921c8c9f2860712b123b60ba81731d2d181e00e935500e20064021803f2a9e04c44748705121224ac30388ed0a4a21ac0de951691db00749aa890900e20064021803f2a9e04c4474870511ea23b448e8521244a489c217817f201923d69aa806f00ea1172476c0c9003a4d54484868b007e006400b804311da13542498675244605bc0d748ed8a6210dc4a5486f91d21a8497292b7113221bc439c995242a) (ReplayFast.packedGroup 6 0x6340de852f259a016c43188c511ba1aa4268405b8006016c02e806100be00e401b86830e7e0abc32b8653051e0b442bd87950f3255343a081230949006e00d894491131a0c39f401b8eda0bdc4ab801b1111225e2ff946f2d95006e00d85d5046608c4452923d120a1a74419401b8c1a00d401c801a87a300d401c803b0c161bcc42787c90ed60f442ec8257111e24fc44b47cb8d0636b23b6c30f2a020bdc4798889046600e449c8907241e1db43e58949127f00d401d8da88ac300e401d86050ac1246e34584f711c71aa436b48c981e6115a463cea51e1e128478348af8746115a434c83125264d223c2c0f105150aae4a28dab0556255a2ddc5152bb636ec2a242ab92a236bc46482ab08d6257a155c2ab285e257a155c93f12be16ec344894500760014a7b8dbd12361aa491e86890b2e13dc36b8869058622bc4638831100623943c282aa918f238c18f88e3118e0a3c96e4dbd8d5253dc37384ef0a1e5a14993974c9b77112c39d4db58d1213bc35686d30dae16ec2de82d71b6a4e5c4cc4db58d5a13bcadf92b92bb60102464c949128a1a7495b88590e3e17fc6da42ab807200dc16188c90d060aaa4c4c321131136be4a28dab1b5e255a6dad3b511910aae14782aa9b670b5c16a8d970a8d36be01c803b260536b601c803705fa5b026d5cdab26ba24fa6d5c889006e557417b830f119223cc14889490b321e226d4c4370795368eb47927e9b43181498d930b007200ec2b0c6810ac1006e00d82569b3b002c00180dd281a02d224bd5cd029e0b64a198130802f005c24b4d69802e35a2397c0170e5d0b8e00b82e29b37005cb154d97802e48ea0b6c01702d9365600b95a09b27005c9194d91802e51b26c5c017267d362600b936a9717005c94e43b7802e0eda59cc0172541266e00b92529333005c9244031802e00c2041c0170105265e374816a932b04fcbfd498983de26221dfc09b077d2646338970b0009262e37396909313499c94996ee930f08049fe82210db520b62a48685051e20b2330c6710cce19b43309610930b005c1d492e093034d340d1819b207925ee09e812292ef04fc25083fd25e10dae025836a9177183445d43c384660f0a0f8c20b03e125ce33d979292df19f4a7f49698d065ba24a0c6852e811e2630487888beb17d44a046ed88621bb24b0c6e927d11da611987688bd71a0cbed43418bd60d024acc67b2ed9254e18992388f070be43c140cd81de0332221c38708851ec613787b088d71aa4bb5437388d60dca4a5c61d1671234623288d0928f1a3c9dd46558dc619524a1c5fd2c0908ee11d9622928317949d6493185fe52c23fdc6850ff51e0e3428782925719fca1c4925807655aa490c66129dd2476300964a9233040c962436b81ce0daa124c24923361bf44898b8703ba45040f58225122f088c1964913860a2e2a124d19b0dfa54b40f491412c0e09248ba95b905de0bc433185e52415244689291c903363e32487d48726cd242618193ea920307b43f448fda0d63e240cb912291e3064483548ef88ca13ac43f48e98bba178c21248e78336068c81a48db8cb6198426748d79d96445c1e2910691a3014c02784eb0d5a133a465c149028e1b0a460c19b03323cda45ecf8d22c241ba45dc23306025eba45cc1092a1e4e9245bc4b3280d22d60a7812d02661314a6248b1800a36441e28e3c8f83215c20f95aa8e77005c91a4369802e55fa00ac049002a07ca007c73b0f8202d400783689153005c10f814f25225d3402881b5115207ec0ff925d0d56531409884c3097a19dca7c829b0b7208f4a0548a9a522053c10f802b03a6573409884bd0ced0d3619c83870699033620880cc913f037c0738f0c8e93048c3a48326913b1074a45480f8df24cf23b3c2310502203c3b38254913711943569310913301ec03c85c68f9f1a6430f83670b3e15ec3e78400912b1a5434e8d3890ff1a2c2484877806e00d473f48238bfa1a6426b882290e71a6426b95088e1b187c40887d108624f52376c3b10c3e1002346c2d12af604a2322c46902d1100e356868b2ead094e30182310502094a1e3c2f904660a440ee86850c12213c42688470ed61e1c9148257055a05e417243b9802e19bc97492b085a70a3c162887e854b3fe40bf8ef8854700a4016816e84bf28ec4f3831713ed097601c946083fb10dc2188c5680eb1a1c2cb85990da61aac6354073a30258d478a406f847a09da021c017010605b411586d48083005c0279308807f0ad4aa0403dac6a0cc200ec51306f5006e3b5884f0de5006611882ff04aa1c9c3fe401784ba21cc465868d003a00fc020894b25ce01d400d803d002e22ec45488b50bfe006445c8697203636248a5401b8082010c2b795f30ad9005e03a801b00e6007443992e703fa01bc00b407590e64b9c00d804300e601d42e185c72a4e1774b2f406fa396099c8b3403d90e64b9c4a5825d0e1a01bc00c89910b32260200cc873003200f2037c9110b32243a00bc01700de007400c80cf1ef2006c039801d10e64b9c0fe801700de006406788cb007e01047b08f5b1e4e098415182a11ece3dbc1948f6a807b01bc01e804300ea509ca9385dd0bd620241fb853b08b5097612e801912390976037807500320f0422b801d007a0104039825d116e10c414597c310ed0976037801d00e60a2c31683b100ea)) (q (ReplayFast.packedGroup 6 0x42ec31f90c6914322845848ae516062c1457e97892d952bee17f88c2922f1bf40f582d5122d2aae18b8c04954b30a418b8d549547317cb918c5495172f8c5f08be72e462f7a53bcc1f06460c5452bc2d3190d2956617831518f526d62f285dd16c125164a28ae5064a272a4a2c321064626d249cca55064229da461c9391289221e01d8039006a3b5a441c88318f630bc1898b5c9107220c589832117cd220e18d831716011e2e37e868726ae0a345cb8c490ed232c219dc33b0d73092418b8bf28677092419d83210f161ae241ac551039d1ae65ef86fd04920a34a968bf703d2157219dc249051a1a1c19d8b0b164a0c3c35c86030dfa2bec3349289164647fc18288348f170c3c5ef433b86760c3c623433b84920a34343920b0dfa17742f2833b1186312c2aec1dd060a44f219dc21b03d60a1c13b428d84d22a2c53c82d30642230c52b426994f20c5c1898aaa849309a442c9211049253a454f424984d22174124828d051e29e45ef930f0d0e0c3c9c2920b0dfa2fec2ee8bf70f1623cc5fc424984d22174403885b04922a845528a8b05a60c3c37086fd14f22b1c35086851af60cec33486ab270a2a8caf18a5686770b4c53c86a10d0e0c3c90585fb0bba1bf45528ac70c3a216c3c7885d10224c3c64782c3057a0aec0f6833b0b1e2a8c2cc91ca86772b1c4418aa5110e165ca4e855d0c86190419d820901d210ec8e1813f2765323e343830f241617ec55282d30c3a2174408931d0b2e2fbe321827f066909261248c468ef31aac2a986e5276216dc9e7932524f10926187824885771a8415d42698ef209a43658cae839f4ec430886870dca073a365c6352a4d073e36b931d08de11e4365965f039e15c23bcc7790d425ddc5fd4779a50232a2134cca3153e1a1c6d4829105f208cca7487a324521dac3bc8c930c0636ac64c923d0d522c6c41a828104a6323c0ec927b0b6e32441348bee9b57324c30e96dd17dd1de654f8da91b5632a465784330c3e48f458f860329d21e8c40887789b5336a46d582d3188d36ae314977724fe1a845fd4da999263114bbb82d295572aac91e8a569b430a545bb44bb89760df46b993129ac300b4017829a97db2b2452e895314fd2b9eab6957102dd2b8611994e924ca2dda544c1dd151d294e5ef828f170525ee5c3828f17c925ae5f6828f1721257e53b92dd14a92516544831314cd24e618d831714a5242e547831714fd241e2f282f0920b0c3c19748499de63fc23ffc505245d1fde29a88490de51e2633b848d068e0012277d5a50d0e13bc3568465271614149ae93a12846123448584ce8edf08cc14882f90c120774a1d87890fee1ffc914876f05ca05e412b48f38b3250ea46ec69924da1ee4a1a857b09361afa46ac1811d9d233e14c816505dd2336313968c85a74fec5e2830f0dfa0b4a465d4b500da22ca449c305112523165709625155522ce4318d93296a0d6c93c48a59f82060c7454351858a1a6c36142d3a7f62b4461282d30d0e0c3c90585e52a5a0bb433488c307f20a640f488b30dfe0d44014832f05ae232caa29543074e1b4a1fcc8a503f50d46187952d03d222cc0ee8351009e23121a8c2d3061e1a1c90585e505da0a6433a86692a5a07a445985dd26ae1bfc018832f05ae0b549c3835111960e6c23c83f90da5232e9c381dd2a9e04c4462c305207d230e18786872416179417682990cea0bc4a9685dd1186059c462827704fa0134018832f094a4e1c1a8c35109f6124a462c30f0d0e482c2f282ed0cd2014446288a52401231618783cb094a0cc2461c687241617942ee932302d2024c13c827d050e12941e581fe8f171aac987943b0f165052459d3fb1a691e2e3c588a5843e088436a478baa5a07ea169d3fb0f1634d46a3830505a6350a3c5d3fb15a10b4e2d3943b0ffe1e2c1698c24912708c4414488f8c2a3be4ae991a290fb587c049827c90f33e9c7de81751d0d218e03f93ec90a7180421b971a902b23d4b6547ddae1a12423ccc6230c3a50a23cacd61062e0c84573476d978a2bbc1908b768ecb0ad40e292f712f51d7e2a5836710291d4607386c30d7e232c977474d8aa21a2433b46b98d0e488a21fc2170d710036104875f0e7202cc005800d087d1cfe0b696428253066415a81288ca71aac2db86890da90b465af82d11865161e5c68a93287631f2252c2890e760cba1e8c30517190f2e35585b926410b463159274845f4874abc418d8d1e124a0c5c3ab08b9058e2c39242824702843e4876b288e0f2a030c2812c5d017e08d805d8056078a02dc6130dd217e412183550061006e01a8039007600dc7eb8e8107d23f52000c94505561db417b801b0002255a001c2532f1e1d92000c039006e3684000860d10f21a0c43e828f0e7d000602d896b00021d4442993b511a9000646a8037006a062c0c681bd05b6000c000805d00be00e434193b5109a1e1c15682af051e0b443ca874d02c5016e01a8039006e1bcc42788510ed61d3c1e8806100b6224c467825303161a0c39f88b302b60a34a2c40618de621443a7884f0ed600d401c80371106230c12b868300c21cfa02dc12329ce016a091c035007200dc466888f0d064854427884d10a21dac3c3874f04ae0ab4030c18b045e0a340ad82f480b7186c379884f109a211c428880710221e1c3ee91ff0e9e5c743208035006e) (ReplayFast.packedGroup 6 0x23442328403265613ac16a82d70652105c93087ff2a9e0e9c95f841b0ef21d341ab84bb02560a6c01380ab02de251c44d81b501820df24a3c51b035a114c07b44bb89d61194356974f099e146c25d47ff89d611943569491020e5d3c267851b1ae5106e1a394ed000a4c4a20bc6870dca177c37c8107092106260ae81bd031102de05b9355082e0754b2e8caf067701d418786b914a60cea20bc1d50a221ffa0eac6ad00ea0c3c34386e511a21194201932b09d64e8416b83290e765f5c33b81072e9a3584477954f2e9e133c4a386f90ef2160c20d8417083a17e4b6b81d494ef03b41994245876a18c421241d583aa0914012829a89df08d43d340b780ea0c3c05b9355170502de03a82f7016e4d5453481a5834a2e7205bd65d26aa02dc2778b96816f597428c923d016e2ba24e7c1eb29ea0b5498e49178c1e14b42298ce7085e4b0c31483b11ca248b2483c50d1b69223e4478bbe920b0a3c5f348bf80a2088404148a982e64492447cbc50c3a5b745bb46ff9b120cca171c275115206ba0d2cba10c3a5b745b840b7939e2dc40d28b9280eb1a1c37e920b120a241c53b955d00ea34846978437060a0284447407594ee241c48282e3016e1a1c90585e50dfa1bfc1e188bf00ea31b245fc8bf05e607a43348299122e11f4a784a77ac061bf45638acb120a02dc343920b0bf6177421b8a772a4e2b4253bd77708b2217426a881129b2165c2cc86d30d562b2252fc61d0c56298a52ad6f30d42368a03ac30503ba1bf403a91af29ea44f203ac6872416177437e86ff0b2e01d42cc847d18d6245c35581e50b1d241e5378bbf120a1a1c905955d177210dc0508907170e0bfc447490785c61a1c483920a922f0c140ee8fd1211205cc866491385aa1b6a482c0b70d0e4d5c5ca955d0491116622c9776914b2b1c6348c1b1a5e0be43d24893852225ea171c0b70d0e4d5c37f82e308fa583c2784849a93219dc407d3db02dd1fc647b8d2085c71a1c171924f26ae583c05b84f08fdb09245c9476d849229a231ec6210c3e186c59a45b98e1e28b21b8c6ad06f20dc49ce4587830a060c7e5455d889a112c041401996aa350c6578ad1184a0a0400c44f189e23b1487781851f8113c6424818111491296a5d91ec878b2d642188b3085c71bf436d86870dae1aac381958d24a2161c37e86db0d0e1b5c35592ff065907c681c90db03e243a216ec431156109a677b8ff502fe43ca12fc25f063a295205bd55d05c602dcb8182dd05fe1a1c9ab803d24161774a938269078a446c0c18f0c878b231421b831715010b76198868724161774a9384a505c602dc57d8289050e26d448b9357007a1bf443194b507520e8c278866705ba449c0c18f1885bb157416e83c51e0a060c88543c58ab60f122aec2ff158d0f1684892510925093e127855b158d02de2528331122e1a1c9ab803d227a3be48d7803904260f14a5a8453164a0ea41ce83a3070a0fec12d91a5233e467402590f501be0524a5080650e721f0c05b955f1ee209bc8aa43c5894a46bc3439357007a3be448b913d05c6482c2ee95270dfa1bfc8d183c5233a11e4369855d0d56515c55285990c7a2b1c6a796dd184d0f161e2855b197a0c5c5fb455d8d0e482c40786fe894b0b8c16d83310d0e482c2ee95270dfa4d5c115855d296a170c3559657094a0cbca4e8afb267a220a2aec55d0d8e0cba2aec33112d60e9c2dc83ab075a08ac2cb82e305b61a1c90585e50bbe1774372876d0aba1eb401380930f1707fc13e455d85ba245c3439357007a157475c90b72176093c1e282688edb0b8c16d833104fe1a1c9ab803d267a468c77c919d078a1e2a2aed13d05ba4242171c3310d0e482c2f286fd0aba26d417182ed0cd219d414c84a5120a4e1c990949d0b0f0e9c24944f18316261436942e38662157414482870d0e482c4da891726ae00f42ee9527065e0b5c39d82e3085a062c4c283a309e244f476d818321a913c637e84f11df23c1478c855b12262b1a278c6870da61aac63586fd26ae161c54884f10fd9161e127919d235e156c0508c4a89e32b1c5498599030646ba171c68726ae00f43b683310aba0a24343920b136a0cbc39d82d7050e4d5c2ee95270bc62c0c2c384f105c652b22c3c68724161774a93833104fe0cbc2ae8289136a1cec44982c3122e4d5c01e85fb0dfa1bfc36987f10d261aac635862314be161c1b08a770b3259342bd4a7795262e3447b8c4c8b0f188c198827f0d0e482c2ee95270bf61bf447480c90e0e21742c3859914ee27ea52fcac718ea244c407489385861a1c90585fb0dfa165ca4e85b90fe231ac311869d0e0e21742c3d30f1022190c2c3455d8d0e4d5c37e920b0bba549c01e891716c20b4c52f855d150a0c846138c3317ee2dec21b8892950b2c8c57980a1060a3be252fc68726ae1bf490585dd2a4e00f448b8331164a2d84169828d150a0c845318b6f14bd2a165408a8516df10dc3b6cf0d2346060c88d455d8d0e482c48b85dd2a4e15743b64b618f2a2d846298c8311ee2a625b0c9390aba2c565f48b148f2b1e545b7496b80f625aa592d525296a25ae040828a8fe3321c5c88c83153225ac03a89408fdb1a1c37e93570a6a1fc43f6881123fe4b346438c53190601d44294b178d5a5d3a584cb1706422faa581c1fd289a31da0fec1fd189210cc6224ae5a132))) (q (q (ReplayFast.packedGroup 6 0xb5416b83290d8e1b440ef8493082e017c9c381070ae2008401285f10bce4a44beb80ab2a4e09dc1b48df31272220c45841df8da21b1c03a832905ae0b5420d8a53016e0c3c34386b50dca19d43388469092e041c24786f903be15642b487790ae2597c9a0821b0046009c39d9567047648f413a80c101de14948f9888f12f712942b3488fa22244243db9038847701d4187897b00ea0c3c20d81df016e4d543bc82c314a6165c11d95270c6a223c6358c6712bf2a8c623488fa6aa01d452980b705ee1b8c5f682330c92234c4478905969a2d3c59d875f165d234e60e8c1f18161d7c602488f8626254cb0b8d368c932e5458f8bf3062609221abc52f217508ee03a830f08361b4416b86c70dca19c4083848f0df2077cb2f80272ace15a4011873b0d0e15c40ec877908d20b5433a849714a6165c05b823b111e0d5c32480c10a4a2f6c8624649858601d417b87990c6653a43d092df0f0e2184153864924fd18ce18b831b15fd0d5e03a82f7061e106c36882d70d8e1b943388107091e1be434381df0ae207642cb87790476000e6368b1117ca000c639423b858601d418782f717da31ac1ab895e83bf01d4363845f06524d5446983cb25ce08ec3198ac714de152403a830f05ee1a145478ad114ba29fc11a81de8c67165c31982c300ea0c3c17b888f0ff631a445280188c6701d4187897a847719d4319823b2cae2ce405e873a91a701d422f830f11a648f4482897b912636844bd49058586165c03a830f05ee241444787fb114a34d2447c2f7111e2e1a482cac714de02dc03a830f0d0a29fc5478ac90dc6506c42d8ab715965b2c56848d3858601d418782f711a62fb454748d380ea106c529859726aa02dc18782f711a6549c31a8905150a2a94148828f151631aa552caa515620a545c34aa596e20a545c14a85858602dc03a830f05ee2a145528b7117062e6c4a98ae8954b2ac45c38aa515dd2ac65b98b7d2e462dd2552c9530626585c5ea4a85858602dc03a830f05ee1fec542824918962fdc1898b22950b334c67b97231a5924161618a85177224143fd4a85984e352c5ab895318e92416148890491a701d418780b70836294c19486d10dca19c416a82d70d8e041c23395850b860e141d5935500f602b42cb88d3127129a61488da091a753d4a3c973329ea29a40c78a85110602847458efb1dc23b1476a81410096083c4694a8581425f0c2978ece94d305ac2928a69110606b48584a69894a1dca529c6870a0a13dca79441ba6aa01d418786870dca02e44908a530d8e106a16ec43705b9294e03a935501720e9c490830f0d0e1b9420d86ab25fe0cca49cc1a51272294c595833b15d1294e189831b180124e603a830f12722c2a49ec0a1118d228646188a1062e2d5249cc075061e0bdc3ca83571272295cb618c8292732c5419096c317d50d5e49c8a98834b01d418782f703490756140875c81731de49ae8075061e0bdc0ea8357058602e491e8c671832348c4a98b488eb305e40ba8fc08d731e8c2de854b1a4516f6b688cd081731b943438075061e0d1c00293b106ae1b1c992874d05ae07549ae80b9016e24f4c008567018306cc0d780c10a41159e2928455835a43121abc1d5276211e4243935d26aa1de405c8075068e001418781cf0d261aa449e845509760d5c1d381590dfd0d5e441879906ad12ee9ae8d2a86af34ac93f885d0ed60d5c5c48c7715225bcc5894357a4fe216490882f706ae12ec5bc4357a9d20d5a22ac075061e2e5c65a86b9189107569d884790d6a01d49aa80b7090e16f49ae85590172159c1a38005074e0c3c34386e503aa11540e786a90a4a294cb078333296a1d641b54a53866606bc0ac96e1128f03b404148b39f9a3ed40ba8e9688ab121c23c8347000a0e9c36393250e9a1b2c0d787e108a91b2e29286cb0a4511560d784551166234685e8f0f02ea4472459d3190a5e22a685d880f82e640423a6d499101d075635a89470d8e0434a4c816b2f4605ba086d0191152431205cc0750ace0d1c0029355016e0c3c34386b50dca524405c810d255207545348133039e15649ae88630d5214943a681ad094a0dac46890d0835b289c08cc15d18cd043627e810d025d02e69aa80b700ea0c3c34386e514d2294c0d681a9031e01d4a48804f0ace0d1c00283a726aa02dc18786870d6a1b942ac93b10ef24d742de8479107a00040ea8333039e22ccb1a86a90a4202e495f8d8901aa261c08c836b1106426c7f3817321c904663ac8883154a0464542817f1da92a967ff8fd31fbe3fec1c5814b0422012497947598eb204645528eda81730fec03b81370516096c43c80b91db63f6c552c17f21a92a168398fb702f23aea43cc87920f23b040bc8fbc90f321e40bf81731d590dae87691910a5e463a05cc21102320dac05c8759a0223f34297901286d70dac74780e71cfd0dae07180df1f8902e605c8fc7221a3f0c02592f2817307143aa87590e6e02e4791836b1e41294e03a8567068e00149aa80b7061e1a1c37281d514d252445294a69a9da2484016841b02621aac3814a538d6a15644a3d1972292234608c90188e9b3ec484e908f0233084415081188acf159ca7a44bb862e1a8493f885924225b7c53741a5849229a40d28b8286af29bc4b68a5c83ab0b5c36394c6816f01d418786870dca1ab405b83c103aa) (ReplayFast.packedGroup 6 0x406400c80bfa0de0ad48cb40198a4a05ac8a4906f232e43140cf82a11395000e9aa80b700ea0c3c001923d00320b7c05f81a50182148412481d5051a2c0c8f6428d862e2aac9c98c1883ab31cc6a18cdd1a6a34ac96183b12d910306001923d00ea0c3c31c80c903aa1aac0e480c127120b541994249995e01d4187833b17060c5c5b841a5800648f49aa8075061e114c31c80c903aa1aac12440bf803201d4001923d061e242c5684019a6aa00643b680bf08a646fc16e8ad3085e2ad205fd3550032000c91e80b700ea0c3c31c80c903aa0b7c34986ab158e072406082792712015c05f82750bee020416a974b03da086c22e86db08f252b41b081a5118a36c493f885d100e15fc56441a5a37a44fc2ad91b08033000c91e935500ea0c3c00c86390192075435581a5049307240609389017e08ee040845c83ab032431c8075061e1a1c37281d50aa60f2cb2b823b26621bfa11dc32905c6015cb3941d5819218e491e8075061e0724060931d05aa4e220d2c003003248f4064863926aa02dc03a830f0d261aac0e480c104f202fc13a85f7015a07b410d94ad06c2069489f8efd049645c20d2d35500ea0c3c17b81a50976075411d861d0c46354211dcc1924fe484c9f341d5ad3a31aa0d2c1a500ea0c3c21b8c6d0ace350a060c329050e0a2436d84fd09f655c46c4956d02de5b8200cc019000648f49aa80b700ea0c3c22991bf160614840d282df0dc608cc71f8ba329d21e8c06084371a860f0c48b40c199ca5b8c2de4019800648f49aa80b700ea0bdc1fd8453003208cc8df8521034a38fc217860f0e1212ea00cd35507f6114c03a830f0181000e9aa8075061e000c11d84530032030658191be80330b44001828d26aa08ec22980750d0e006406081d50fda09245b9829f174d0926148961719ad075611982f716362bac59b83c329d210dc8dc8b330f461be409140c188a602dc06081d507f2092457443f98c4a152c11986e30c1e0ec4b6887310f461f4ca7485c115d9075622980c104661b8c0ea8b630c1e0ec421792c30c7a38ec916428da5ce13ba060c0c103aa183c2178e3b2da61f1496141d580ea0bdc1248b71173a2e6c3d292e71741030605b807505ee03041248b7103aa2e72060c54b0c5a08cc371860f07625b4439887a30fa653a43fe85c116e90066371935500060b4405b807505ee1db400c8a6f01820ec452e8235103a1e8c3e896470b82180455e40c18476030452c423b80060b447dc84ee818329fc03a82f700064d543b6801914de20743d1880705a2254c96782c30b2e4c7435484ee8033006400182d109de4b9c7dc8ab28033000c168935507f61dea001c2d126aa02dc03a830f00060a3454788c30d52549c9738fb90bba08ec563801901820fe4530831315050fe6b9185991595030652d831314f9006652c831314f5000e00c935500ea0c3c623801905a24d5405b8075061e000c354952725ce3ee42ee8c6b04760304636423bae961a1c41a81df27b10306634859912bd000e00c82d126aa02dc03a830f0d0e1e5416f80030d560f2c4e78497162a2c2406081dd086e00ac8a4914307f2148420684130b29030600186ab139e154c03a830f0f2a02dc3728b1503ba452429091470c621be4b638b09086e450c431845d02620302001c075061e0bdc635800300ea0c3c52b8c830b3208ea001c795162a077400142df816e01d418786870c224ec43bc80b90392488423c835b0da61b6c16a81e30046009c015873b02de57340604019a6aa02dc03a830f0d0e1ad416f8fb90032105c2a8861127621de405c8649039200ac91081e308f2244a00cc31b0031192616f8fb9016e01d418782f70d0e1ad437281c90c9218449d8927b244255bc23c835b264a1b6c16a95cd03c6008c013873b02de0302324c41706360c4c61e8c3917025f1c61f42dfa6aa08cc05b8075061e1ad432482df0ef24b9c00c831b082d0b7e37189050626234a168c075061e0b446338b4906263062168d35505a212ec5628fb925ce01d418782f70d0e0b7c11886b918d62f9c63b8c4903de1d9a25dd355097632d235cc6e3016e549c97386190d722e5c5d28bc917961d7c5d646b984921ae4a7442df96ba2c4c5788b212a4e3ee411994e907860f142ee87a302462d5a168c70526aa069427784bb00ea0c3c1688b1317122f9c63b8a910c422952168d355034a13bc25d8a69158a01d417b823305be4b7c43087a30ed6483c0ec80b928ae0b44b0b81dd15e102e634386110ae202e493d42d185a2585c5ab44bb80ea0c3c25d8d4f179e31ec1e18ad689df4d5403a830f05ee1b145688a5f151e29742778a7e8d8b069403a830f05ee125c2b38b1118da15a611884371051159e0d28075061e0bdc57092df10c24a6cbbb8d37177e1de41e188a4892f01d41878019803231ca20bc8a3114108ee03a830f05ee2e4454c8c8316325b0c52b41f1ab1a124a0e7c6a10d3a1a7c60841c983be01d420d8a5326aa02dc18786870d6a0ccc11581cf0cce1b14249848d29221be40e485712cbe232c0b1805f004e00ac0e3807702de0a2c11d825b0a4a25ec0f841c9a92208ac35a94f50b861c0c4b583ab0236494412d802b03fe08ec29285672292129486d81c903e108ee0d781b3019214820e7c22b1af2073c9d185c283bf01d420d8a530b2e4d5418786870dca)) (q (ReplayFast.packedGroup 6 0x2ce45cecb73153627e4bac8cec97375c4466f9711086232c25cbd1211e26060c8d34b19972e2c647e44b979fe6060c0c08e90963358f476549fd8b4e167c65b494793fa251a1cfd0ff163240ea1c0c39f07012e4e0de89f89723526c1f84b8582aa4dfa5c1c1510a0254ec3ee4b398d021a0c5e84aa1aaea06da475c61d2fb9238614c80308aab23ac21988e088e311c42aa835e8f231e44693434580622ce41a24a9b8b4e167c696482395362a844118a9c96fb0544aba4aa98bfe180c5544b7b8bfe54445b84b739ace35c46af4b718d065ec25b7d3cd0ced2d8e04081ea96c30eb495d4b57a4f20eb457d4b33806e00ec01a8e8c8aaf078ca4b855694d329a459949138096244a5a4c4af04f6492a4a3c9471f2204f47de4a0393fe280a59bd69308665c3a59ac3ad0b9256cc03e8b2491a7234c7c54a6981ca29a2599ca6901d203847634b31a01e05fc7854b2b806e00e401a8e8095e716642d38c3a9567108c1cf8af2948f3d54559903a947b291c520859f14792c961cf93529567068c87f49e98aa21a44ae8910f132916a62d485af0b4235724efcab3042208648a24769939627ac4ef89a113d216643b449918cbe2642590cb212312415415b9156964730dc618951d18692c86590904b0566410a590c2b50572453a58dc2b50572454258cc2b50572435a384c70914ad291e2d38a46962b198c6bf4ab18b7e2ac42d590ea8aab15549894b1392d607242804b0b833e41ea584c1d300612bee2e385bf044e59ba579c635084e108c1dd837e95c3011c5704aeb8c6e4e224fec14113f92ba610782152195033604980cc8ab73f1423e91168aaf155c33b434f8072156c1c9834e95c3012c0249040956744e410991929563084410c90d29557014410e8082954b2a947f682131f9d2a9610882191fb12a8e8718f69032e412254cd0e303224122545c9811ef644040cb905e8fdb1fb4267496785a2259a544c0e301ce3b3a542c89f01c63b3a462c8c513f327e46934a83a46e1c5438985dd0f81251e0a18141027240ba2d5c5b10b56168c6ae4731809a251a384c7090e62066c0cc8f2a94f729ec8f7838d23b529ee1cb838923c529a653480df01ce3b8a534cebf01c64382530c61704d9297e5c5922a939f273c7a480d71d7d296652c8a6114bd27fe21b843313fd295652a8f4e94c3038c06e8e7094bf3b1c06b8f4e94b3037c07380d91ced295e8438f57033a40f2044d02920ce3ce4044906294ab239c87b4a539f0a065c83349fd828e04ec7c949f98b3e5a6a462c7910b4e5c42458c8c511623c6a1adc35b06b2185a45dc5ff0c8e2084908871f26365ec4563867b117631fa4e7c0df01b239ca3afc2330ebd26561d68500874f17fc33d8bd6867b0e9c19e839b0b6e0df24c7d31b0d0251f24bdcfc51f32065c791495f8f2247b249cd0bb2236064483345638ac6185a0a2c14102890f1689483c5164124860cb9022922f169c2cc8ada92270114799437b81b603847384343a7960dec1a184949217011c4ca4905a0e2065c7c748d3832e41b20a2c145027240da465c13b02923e6a462c19703363e5a461c0ef0bed22c60cc8f1e914b03cc22e48a3898604d2450c39f096e0544280488f8bbe17bc1f9487fa97e110a430c04b0092436241ad635014e184caad482d897a1982414c18f0336064c4cb8dea904b0844ac7481d8a760f8443147ed83521322167cb85176e0c6c576403f82720ad401f957b059d1f4ea0b80308f8b02844d847958e66060c41247919a7e10dc2198c948ef71acc26747798b4e5ac23b6c17b02fa39fa399cec3131d1cc6810907d032e3cf2384c709034206540cf8f2c8e1332fc0c981911e61075638481d503223cda384d08503aa3d4a006c2650572003237fcce118ae2cc44a98c068d9339ec1fe8f068d8b3ca41fe90088d730d4c018433b83de0d9c19d468783de2562324c67b2eb117de1d1845c8bb304c40d745bd81e25ee22b3c5132ae513be4168858897735a44b044978c0220443e483c92cfa19021dcc6730771106e91491ff052a0c5ca7e441784660c043d34409a83e4a7a1fcc46509d2124a1e5c10328d50cee058862d259258243c885d90811005e026801685c71b24a4d41cd839a078a16fc3952fe90b460a2814902963ef214fc5e90be61092146c5ef0bce109204cc093013209e2124c3e9291d091e36f873283eb091cb8241df983e0b1469f41d58326361a0e4c07d2dc9071e13f8332834b578490996da818318e4a5640b99f5641f40bf8eb0816f43ec8008173215d008e0e981fe80034d54000935d0a0a13dc529841b12421b6c43f93870a8e00b46e640198d521b2c38a400382e64062000c001000602dc3654001a84e000405b80030a4a4722000c0b70006149403a830f02d6006416a82d7026600040f5906f218a45240cf802301720c5c4f240b9939a2a244fc4023833e2f6c4fe4001816e000c00c82d70266077c03a82d50a4a1a1c35a861127621de405c92210436078c41e847906b6000401181c723e61cec06a80c120de0ae48b240c1a0de04fc8fd81f522c9006634380190c224ec43bc81c927ae1b6a00cc0b70006149403a830f0d6a006436d9407018241bc8fd852502d6465c862819f01fa55f2060c0b70db6501c05f4019816e000c2928075061e1b940e494f50aa61aac9988133020e) (q (ReplayFast.packedGroup 6 0x5f3c38983310e9a179c34582e31a9719dc23785d099db147c2c58332808733b402186d113d2005a676c6a90e2600041fa8ce98a1659fa673c17f1dcd294e0b38297006127a6adc83328aab2a2c4ff40438086006219dc31f067506b6529911a8087005c354871300860fd404685e70a3e48dc37393210d161b5416a81ad08de19dc087934b066106b697382010e26179c00b95310dce58cca4d810f035a155488b91a10302402a2aad1630aa9010e000850b19ce13f434586a92642010c4f44ce7802e1aa438985e70bba1b9c345967f08de19dc285920b0e9b0ba43a64c01980243da622d11b056f3c340bf901080eb43b481e82b721b9005e00b8517188a14e429e851300ea13dc673948b09020fc2673c10125ce32fc38492e726ca315a65fc3ad0b8e089cacc4aeba5ce2baa65bc63f23a5311600b8539187130c60b98181215122064408fba973b30c48c2480f986e2b94407817318892c960e4833486f703941bd48b3916632c498b401780ea005c29183b50c6a4b9cb5486a9280e52e49b28b9d02aa4bb4240847d164a59841f84b9da9720e7c51e8c52953758cc6ba8712802f005c6e380751536120423e83f12a6a530c0d74b399672452c8f791e3233247647c79071042204f406e8924953701d400b92e729724d9428f8dc726aa13546298a9b173a2dcc4fc88a90d0210cc6744cb1916605cc0bf8eb898a7406c8938173218d30fe09d8147209d30ce83890490c7e419a618d14d0aea45ea2e8c5dd0ba1005e61984fd0d161aa43738c3100ea005c0d74c3198621c4a00bc07909fa1aa400b80eb07ea1c4a150d12b1fc2456c8a99047007f0a8401f4beb85720adc8c64bdfa0be411c159904e92430acc92d419d833a2f7c0c9892097bf3cfc0c88f34835b0cc419780f102d901d65ef853900ea09ec23e81ad14c101d65ef8539035a01d42854bdf835a2d5a4cac15513292e960568bd096af448c8d48177218529860568732942305dc0b98ff693d33ee42298c7e835b06b427a851316ae27a4080847d090612045f58155142258d45ef91dd174a29846298708974b5744111805e94c328f489085f5996243021cfcce1210e40f40cf9100835b2d5c4f48a1102aa14049e48b25132a09ec080847d09062fac13f8c932c6a0ca4b5486690a4617d418893b10df62c4c474826f073e29840d6908717262e920d6c1ad02ba30fa1cfca3d0ed20e7c65890b319ce427a658c1751e25315e51e91f893d32fac5088c9316ae147c28b81550a024f2423e86e72c6a315c4f493b1061e208c530d117217205d478449e9ac6a2fb413d847d0902055408d8d9900560094082933b03c6033c4f48a6098af54d40d74beb9422324c5f5853918fe0eb46474bfb89062e125fbcee71e3218fc7864beb9422324c5ab8155132a11f463f4b5794221b9c62b853904f632dc65886f9197e148c31a8b57192a1994b544b5798ae14e45088cb1197e32dcb1a827f08f211eca038329061e4b9c38494b916ae1da451e931917d62fec5fb8ce7856a409a65fccb718ae284429c8cb108f2324c28f8cbf24f258d418792e702f2208e3c88b37118a2e6c0fe876f05ba208a670cce1216a06648144ce1832a4f0a66fc06d00d2140265fc539197b4b9ca5c4cb79422315c29c8bed0eda0cca643cc871fc932c662b85390a15243631b890c992b1064bde4c5798ae58d43ca4c93875214f4648c8630a01323e973938d0665321e80d863f2021320e0c98f7a98af284462b853d09ea4b9c199938d18fd315e508827b08ba4b9ca5c8c7e9423284423e8a110d521b9c62b4c7fa3d6460431f91f898af05547328106808703c4033804298a71cc4143885688bb0ea422e4c4d85ea0c42625c227279923c647891229423284435484f72d51067681a8f4f033a41fa622cfe50c7e406a54cca99213123c647890c2915322a488d4c3f886e311a61ecc3b21c51e563ca91229873405c89181732185203e572880f186d28465088c3398721b4435484fd09f61a2cb7080430665284635492371f7230cca9c80ed187a13dc2298a11186d30f63688a7698773f940b99098987313ec34586a90daa5b8439d4c37a48e438a619c6a90d1613f43738713035e30c62f394c6916322c427881810332066c7974b91972211ec2378479111e19da5c8c9911721301e9f194bc8beb51642fa82f4974b2e94859819120b92c8e1da937295e72bcc5914c019dfa05fc7fe4bfba00605fc78040718bca01c213cc27900ae01c21a0d21706824dca5fcc6652ab52f560c090a697a32f445ea8ef502ea42925eac17717a9284644081790c7e2842523cbed0ed90d0610d834094232fac5088fb291032fe444081751d0928460bf8eb691a7234c523455b93420a044db417982f2156c74781751f59156e0b9817f1d6505e683f8ec702f2156a35cc5df0bde0fba1a2c3b70d720d123e9d52d119e1f4a501c5f11c1527fe4ff8a0308622842489c04712251e569948faf02ea3a423b6c15705b11cce3ca87330eda3a9c7d04bf991023e925fbcead02fe3e9a5f6c081296d14de5b989f90bfe14dc3794beb82e605d474a4be99b723614bf18d7d02e636025c9cb9314792f7e37385530d5e2e125ebc22b0e612f560c18eb497a343c4765817d21052e960ca8199204d0a36702828c97430ad492d4645811a191259ccb731536) (ReplayFast.packedGroup 6 0x50c4124129827604a2030c60300c117be2ff971c82e3069c0b8428d851a17ba501c5e71405232e0a088ca917308940f143bb834e22e21b9c3bb06e50276300809c879b18041e6446788ce48c26dec6012ef510fe074843e9b771a0ca324db98c36598a6cac6e91b2933966728431196936d625991f69b631d0440d4dad9ae205aa087c333021e120c2409491249e36040d9851b096235f435c87e10359264688995592215043e08794c32cfd043e6d6967f1b0235cc4c884650666043c63f949d0d22399c33b4dafadf24d1a6d6d67f2c5236026d5c1b72c4204240184da98dca1d845c2408b8116029a6d1d355015936869aa87e09b3312c45c24d878bc217cc1fb433f8d1e4ec437d8495067e17741cd84209b0306bc25981b49aff40448a1918f237e00fc833422f9e2a405c7c4906b045e206a6bec0ef2f9135ee6b886e5109117be2f785e7084d35ce25884b9036d35c6374936e9ad31ba4174872f0ced092e74c824b205532de8ec8cb722f1359e15a82b3208935868f694a7230519be33786731709357e31c96b52b792ba6a6e855e93fb2ba4864821121bd235e1f888d7224203464fe80d09abb0b1c60d4d55a5024a0c40c4d4ba92206ca649d4c3192533b607380d91f0532fe2ff96888d731ae45c285e10be60fba649cf11217e05d488f4c57a7c60bd258cd5b9163117d63c88b9b0b4e17d25ead491035d2d2602881d306892ce6102949715492386188824111c12cd601b90769613014cab4837516112ace2fe8603158d208e9f182f08da34d3c89241ada2463c540ba90c281a3384465d4017802e11f441140a983aa315a04bc3ad2c3616fa021c3a91671005e00b9573002e025c0219369280e2df4b504043812e005c368804326d2379c05495b903a902a606880a9035a005c9ef809707c61b449b48de715662cd2589c3ad23b928468938a1117aa3ed2068c0972c6a010a054c09700860236adc8c3880871b4404b81ad01a2208c5898017008655cca454043802e4f7c3848043011a32fc44c80a89047005c8fb40d1835a025c00b93df01a2208ca618ab316270f8c5a4482381a206b436880972916208c5898b35802e4f7c1c084d50a122cd2589c0972c1e2c4c04b4b35a6a22852589c0ad012e034441181ad002e4f7c44c880e81a3005c04b81ad01a24d1c61c482387c6208a3d6d351141d1b4604b801726d255cca9c81b6874b11ec3d640d184f603cc2a140978da2025c281967e812f005c0d686d1012e054428083a9074a20249014097835a1b44b3f801726d22c4c9ef8cbf0dce4d94281827b166a03440658eaf0c6a0ed40148665012e5d841f08420966b324c4698b9322492c4e36881ad002e4da4ab981b72d0e09ec07787dd8a06150a368cb35280e005cab981ad166a1b44b3f87dd19da005c65e93df0702135428293df26a22a2c50a47dd802e4da458946d1835a1b440d687dd169223123eec017035a1c54199865b0cce055c3ee85010a865be422b4ced87525dca65ed36910ad245e48b8ac699230ea46484a1594362864a8e8a1495372a6c38a42a5854a43d259ac0172ae62cd25a4c3a90a7e324259ac01726d206b438a865b0cce1b4459a882316922e0e5be9687036e01e43b68a769693005c9b481b3036a05440988025019e03b44624b358fba2d245be9687166a06da5a4c1b3036a2d245c148c5918a30da5a4c543167303bc22b4b3581de150c13d4ab1aed62a6e90186692895273e752817f1f3d2496108820b22550dee1bd89ce920b060c0c08e96904714fc22946d5828204ec7cf427787260e348e641d583aa43120f3c5e72936352a0d6c017284d01c6114876c803b5eac87a4019a79a15c200bc0192a52005a00cc0712986005c038808d0032007429c827b014d007600b8019035a079c038899104ee32fc357801d28d514f60e685f8803b0eb4373802d29321a4459a801d0da909de00b960f00e1079e28b8cbc835b005c0388019035a14e413d9346835b06b429e801700e202349a58c7e835b00640d6936503ce005ca9892e7169106b600c81ac83cf006428b8dc703ce2a6c00c801700e20e94280815713d1079e00c8517035b005c13d948f00e300640d68905002e208c04995c3035606b41e080192a6259fc29c852302d657d413d8bed0c6a10749b2847901961d4c03893f703ce07fc13b8329128e2494551cb9315132ce478c49259562446c889910b15122492411c1ad0032208c482d2e7197d208e48285131046005c94b95770a720064a988aa30ea62d265458c5695474d940d64905803232f400c8017035a208c9ff8905252e2a8c1d4936516924f1ca988a8b192728f4647cf19224e2ce60bf901a954718d421292e72ec124162918823835a006428b8dc7002e54c428f92e726aa52e49b2967f08f20f041c094b917da13543b681eb16711b561d695b2835b06b400b86d50e9b145c0b546d5835a005c0b58019002e1b449738ce9035a324c28f82a30daa11e493c874d10460ada462cbf702fe321a3a6d127118a446a36ac68f27621bec2ee87130cce5fac6ba41ad835a14e4b3f46d1a5ce0eb48ee8c8e85c741240cc9174835b4fec6744043986e2414551863f0359006627b86a900860ea400c94af0c6a1c4a00cc0430d5200643688ced2d51006600c86a90d161b5400b804307521b9c28f8453098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xada054c00b000e58d404b8499031e4c1c6b9822f0966142c0548222845f001c95242239f12477c8f583fd045d001e274800b000e0134111885709da3622111c00b012e0ca40038a77009a088c25895c109da3624a9c88b308fa120c24086b88447002c194800714ee01342768d892a72033cb9b8093000611f41d2400380064c620f3d01902fe3c5a044c1952391001e274800b0652025c1f984a9096612c425780070dce597491b92e70e26028c1fa80f1051608141118bfb0e12135424c89471afe02242758a14814756e46d6847f1011001e1f980070a4d02269e08433086a0224b564007896212cc005818f035e56e4003848108fa361c5fd40078016025cadc8a59095e12c425984a907820ca424c894708ba59fc23d847909d635c4599880903a626440f396731722028c3098389000e5564aeb863f167111769e082b70d8a05fc36443f380160ca404b83f3036e1264545912523da4724837919719da30fc09487410eaa07142198a0e87e712dc04b83f312221eb21f9c00b0972025c0da95b906221ba41748bfb17210a8683891271b8a431a0b8c5ff2b4e538204bc00b075252d49aa84ed0016025cadc83a9098e05c48fb84a90962146c6d689970cc6127cb3f4171812e002c1d484c702e212a4258851b08f636b20b8c09708fa002c1d494b507ba131c07a8aab253205c4adc8329085a0bdc26a849909d62c4c9b280130542063c6e091fa85432c4c1d494b526ca03d455584c707f60f0426a8aa3139e06dc3988411040a088c05182a12ab22fac57991d882e3002c1d494b526aa12cc8fb800b02a2013c4c28223097212dca978d930752025c25984ad2b72056c26394b5076a10b413f82f709aa0f841ee847d0ada13ac009847b1ae205c42158a890c3222ec5b94097812e0fcc0aa8c3887e7002c1d484c7012e30e4a5a811b192600949a543a5897202a204bc00b075252d4284800b075252d41ee83e111b2131c07a842d05ee135423d84eb09da11f455588bf18a64a649b287628117187430d8a488017022c00580972fa60ea423e88d91b3e16d470340978116002c23c865f0bbe154c2758096869310dc67241f3a43609841328f6283cf474caac91da83a717842f983f282830de412240198d661b9437c867722760062044c6d50e6e1d040448125103603f47da400bae02002a001c0032189035619c838706d9021e0bf8ef08017022c2758349074a002c39a850b0dca114ca1f83fb08ba03bc06a8079031e11e4232847b075211f446c849903a612e44508557010e05043b9891683a70d241d2800b08a6146c22e80ef036d004e29b912680170e940c7808b08f211ec2758349075211f446c82f709324d9428481f3294a18ec0e98013139e0ea446c800a83a71acc450858d2b9617a40e981e68c770d2417b808b09d611e41d293650a1207cc6be94a507c2063c232847b075211f446c842d09aa12643e18743097212cc0958d7102de597401381ff04ea18ec73695ae8e870ea423e88d90e86004a3e1cc530ec732c429b41f3831e0ea423e88d9085a135424c83fb287e07cc1bd8c8f0a6e021c25b874283e70f040c783a908fa236420881f31962069c3a1c9cf0017002c00843a589da1194045847b09d60d241d488d9074a117422980ef287e1cd43b187431b5a12c448847438e863b745c98a568ec7022c23e8a3d1546449a39ac47924f2142a1d2c08b08f2119423d84eb06920ea423e88d926ca1cd41d28dad096212e435988bd147a47ea1d2c08b08f613b41d28743896612e47369706874b0d241d4808b09d610b446c847d26ca142423c87350e860bdc26a8499074a07542578527278e3704629474385ee1354a1f8dc1191d1cd69b283c1093235f4208943f154607ca31fc17f1e09004e009903c874b32c4009901c8693022c23e83490e6a583c40743499b860f04045849918663584257873507d20e940c7847d190e206c53d8cb70e861ed41a4833923b6478c31f917a8e6b022c23e88c4874b022c6b084b1095211ec23e8dad101d0d2e107914a84ef11ec6b883a483e730dc6be83fb132102d6025872900ca1ed43e181f2810f050405a8ee722f645e40438f6882833c648f191d9010e3e3a05acb3304ee085c051800702823a5c8038f29010f110c04394bf0169001e02a872d000e1c7439c87bb016a110c7bf42599e0a05fc80341f38672528c1b640a3a01205fc783401390ee011c7678fcd224e438c88581391036085c07093768023339c7f2400b91b22a24072813b008e23641ee8b330782085c6e48e97200e0e4c39587290e3a1d8c39a87b50e82049400580110026028c12c834b05023f6c2cc81e503e63f826e4c13b008e206c0bf87472b2a3c1252bc6d11b92295a6dac3b52ec52296983842283a7074c92e408b9cca022a087c4af1c99022e8fb84b10952022c08788a5096231fe0548c38914b36b41998691293902a67338bfa811736d463f8dd91ba213a4275810f01e652bc452808b287e4d94b1480a89bb337442748c7f01e652bc45283e50826399cbcb4dd5a84659fa6e8c4ed035a372e928967e9b9310546be4dc7821251aa45fc097117e4a626e2d4811f1d324e1da84810ba2361c5fd84b1096a324c2154dc3896635826e0cb930a6d19be331866e94a705945294ab18a2e2ac24b3c14112cd263e302898e904b) (ReplayFast.packedGroup 6 0x1d664528d271a56261468387591aad2616a2e884723fe5b346924979a68e043246ad6ff030a2352452c8371149245e3748b8491b33fe487a817321511a7634f869d1a05235e99790e290ef538443b8cb2914b00046928d2b0f8717d467a87598d3e1f0a2c3c8a5018902e605c87591d8a05cc74542698b0e09a225cc4b92351161e2c38ecd03023a4a45fc47d235122ee34f8c0c914b11f48fb48a195ca30dc0ba8bf6911f2a840da488386221cca27dc4fd09f6362243bd7a7179502f692e80bc906f005c69248259a4e27e46a647c39a524adc3d6c5ff28dd1e6e60380ac8f13035ca5941e183c20cba3b4c8cb028a3f1a3b1c005068e223a3a2d73d25451d0e32f86730ce21e2239ccbc109ae2eaa39ac07f00ee116a0c5c68b03150d5e1ab90868bef3b3c2978f0c894b12948924193832617dc87c4089811244922fbc193210206847a8418b831617dca69435b86b6123a398c731032a577a398d0b103363d0a363c6cd0d8e19da37dd0871eae068488041938df642b40c98f728df706540cd8f408dab47240cc906e8d9f3ddc82d819721f91b2633e85a70c3a5b34a3f885d058620445f745f58bea0c241858a708d8b1a0c2e746b9858e30621a4c2b70692169c5cb463f989232d41638bf484bf097c63d89f706462f9a31dc6f5055917d656a830517990c0618085f5060e4c12180cbcd17120c0453845f595aa0be463c45e3827e178a2f0c0f30bc117cea3a8ac68bc7052c81745e1aba64f8ca4f45b5a3e241ac25091de8aaf086c0e695d88aab199c24642e786360b9a29bd12303063c5225cd1230302405a1e8d70307a22a4a25bc4b709710a8603d973a811b023415044b9983e506452644b7983e0c5c19189fa8477218cb7c823b05b112a64b594b4893f19eca2244958d2a20dc360447f8cfa1b02238c69f0d42303222ec08d1ab1109e302951e816b02d463c43f59ea6068c81c43f38be219cc39782f487a7530c05595d30122109a1d2cc47058e2fca1a4cd4f18ea0b1c61340b5816a356a19fccb501422b5a15bcd5918ee0b1c61542a1998e10bc678426384c609841328f3a84c73cf41319094853f3ca41318fe084ef30b41628bcc845f184cb09422381de116a0fec23307a5079e6a297871a9105e634a867f0fe60b14a07410f858a254a05ac2c7185900866428bd912da2da200fc021003e05a45f440a998da2d3c3fe8c1e81470ec4afe40978f362092031d6ed183d00660ec95c6802731b418b8c1e801739244bc40078016001ca4185510aa60bdc1948d792d8a16a400c80131cc90066002803b0aa2154c24c8e131c62381cb628e590426051c03189f9086e02d40878e6a8027154c6bc8b1309aa10b41d488d9296a11f49aa85510aa61b3c0094007800e1a3c37280970962443c5c2801904462c5200cc179012e001c187851b02d61b9434784b1170a002c9aa963509d611e400c9279287e028a04bc00b000e4d54b1a830f09da13a40bc809703fa11f40f382870e6202a20fed3550d1e119427486fb067e17742f18da9096a10820f3c0070016025c0bc830f26aa58d423e801908f249e4a1f85190d1e119427583fb0932000c6bd84b5188a08bc0f38437132102a6054816b000506764e7903c82f3001c3728179095212c413b8179033a147425784b1096612a400386e5012e002c37b86f91b5a2e1427484eb0a1211e4b1a81fd0ea649e43728a830e12155451e8b31223106760bc84b10952001c372819d04ef1a3c5fd849504471a3c27484b10dca0c3c9d8935508e1067626a817909d6001c284800b0dca13a425486f70df211e40fe9279033a58d42588b85012e31120cec791011a51d45cd4087810e3fba0bcc179000e1a3c276846509d613a404b800b04fe0ca41879355276258d4aeb82231b521204928949102361acc46b81b3004200942fa8d892596067491f8b210ed1088e24a835f05461e520bcd51902f107f61158b132bae1acc5b7857082f3002c00385092c6a11f427684e9012e0c3c0fe84b902f20a1c6c487312c42088a0bcc47d2e6e05ac42b855502f107f604b80070a1211f4005830f2c6a1a3c276846509d613a417b84d31b1235ec0bc8791011a07f459b96bd0789006623c868f08ca13ac2748b130032575a122d33704d9088e48889ff188903160f39124811b0d2467284331931001e0058329000e13a427680c5011a58d4122804d14ee36249d28222848b0fec24c850b224646548e38f151f12066cabc87391baa1d14094906a811b0314005800709d613b42748329011a013453b8bd71b1250fc9b294c3274a028c23e8c928147314c4fc8a3d037a4c62046c007076a03140058465012e091404684b1095e0a7c2128bfb014630e2046c007012e09141da800b0846109c25a85e907ea2fec046424587820314005800709d6119427483fb012e126423c847b04ee12cc25884af1b5a091447489911626586c5c982a084ef0ed41fd84990846109c48893e1096e12d42ee8b132c3636b40e9ca3d05410316003851b254a001c00584ed012e02a4062934b0a3611941da83f5084212dc25a81b31b9611e40e98276845f220c4fc91ca8153146c452400780160ca40039635015229dc02684e909da362406780930447142c0d640a98016001cb1a80970152088c25885270dce2fec6744223922227fc88d91eb08fa)) (q (ReplayFast.packedGroup 6 0x1bbc427884d100e20443dc88dd0afa15ec32096510d7e0a4414a820b06ca03a426d9552855313dc34585ff2eea20c469a859726ca1b4c36d8caf0cce0b0cbd38dbb109e044c3e486550db9027e35a82ab19ba34f427b8c25178a0a5418189630d06222c5b8884f109a1f2440388110f0e5dd44188d350b2e168c2d093650db632bc161809f022e0aa225fc4bf1a82005425f8c7111d6525461196dd159d12fe00a84bf18d631b4311928f10ba1f444038c5506ce21a437697750b2e311c9b28c68897f12fc66b8c1f00265bbc42c92112f662b2a25fc303097e1eb49a444bf860612fc6024015802a340467f84ef89de317a2a7c2c7181513be60582bb8d420aea00ac0150169118e3d6928088c30c0c42392290ffa2d52213cbc311f22d4a1e7c5970b4e0af69b28d3485770a5418183170836172c2e64015857600541e78d490d4e15cc370842711fe240c62e8c85171e3224314867f051e0b14383849510ba216c2cb85a70b6216bc3e888110f1e1ee464086c309b64d9462883b108624ad437684050936128406d892b057a0afc395854f06425102213c2c71a890f3e15d8015084e31cc00a82bb084e351c6a1846119b9027e2ff83b108624ad494583cf013e1e02230c3030cf65ec442687b9109e1f245e295f7059234d42cb9365195e117e9458ad0884f109c2f5934910b21c7c63694cd170d109e35382c7052a0c0c20d83170b96211ca678bc08577308c00a8c2517ca307c18185ff0c3a091ea648c20847301dc457423786220cba00ac6ab0ae6091c328865708c61184213845f0d1613dcbb486d3058635246388bc319b635044ab85970c520c5c17d88f90f4e172c6aa82bb047208dc104801488bf195c328864b08be1aac34584f72ed21b4c16185eb0e22165c2db84ef0c525bb4a8f860518d113be69a8bc52636263c42683470f0e599436e4247884e1aac34584f70da616dc99986a7048e352466d8bc31a6613bc9a442478bd61c441238bbf1a861614636471186121b061818b86848f187c2ff86a7048e31ccad18b86848f17fc25f8bc51a6a152412345eb9746337462a83090b0912768ff96ca884f1aac34584f70da616dc6128be516ee306c34f8c1f0c3a308c1818683084d0a3665c95130e2102d605a828d27f6127228fd35506be063224ec0b5093a134628f9572893b12741468c671a4a348c668854b0c360004693883710061b8c9aa8ac52d6e328c11996a4893b4b9c05a435b8d461e3c3dc9641057a1274361428d9a4a0a346944301ad9e2004030428d8d8217ac693830106b602d426885ff1a4e19ec36f828d0bea1bbc427884d100e1e1c3dc87c30eb22f245d6861b0b3e15f4158d651056223723e1c811100e30a4540859f0afa01840f687e916011d66693828f058a0b24154859713f2044c9b2850b29510d6e5dc835b29991b062f58d27016a59b43608d288dff184c3e146c18d5e18bc5dc94cd109e21343dc8cd118321ae416486ff194517ae6928d290d160c0405a86a909a20a342ff86c10d521b4c2cb85ea8d8318bca9345eb99ea2ee46688d232f2a4ed22ebd539035622ca2a6c54d08c220ba1adc84f100e20da1a1c57d04c235da180cd2918ce175c6938d25060219ecbd8884d0f721e1c05a828d19ea2ee460c88930d320b1416495f72ca217ac36082a90b2e348469181d90a16044c3a986912cda15ac1ad83428dff165c2d393651a411b0633d97b1109a1ee43c382a70d8207642d392171a41175e05a8301051a1a2c354923d25ce59d436986d70b2e0b0c37f88f50bae1d6463b8b591856254c6a845d78bae2e2247acc7916b6354c4a98c2c8eb3533442788070eb220c469148d5a4a213c2452c6690dad02d605a8d2a8f870d743e1487796ce1b4a3eac2c512d11f0e34896128e1b03743ea947a816b1c3405a830f26be54b4380950503d21f0c56247f18b4e50ea3e1cbb90fe2328a386c7c31a491846341978c8247184409146b98c021c3205acc671a5602d435c483799ea348c65c8cd0816b000405a4759981a2cf49678d028e8719943a145d796f22bc44a98bc885770a542eb82ba8d731ae4693469d8b3e0e9a05ac0b51a5519561a3891c8c0f17fc33d97a888e352d419940b588e2349c15b84711a4e02d463c82838cf623d4b6640b588e2349c05a84711a4e19ec181828288e334ac6338d2508e234a434e861d0e0e216438f858786065382238c47118ee318463c96cb10b21c7ca668b8888e311c46ab8c2b06065bb43418bca88e311c430e870710b21c7c1808d29299a4c6c43b9363178d091e34182468b0b1a0cb7644bf8836211ca7042838c3a11c414143498c6e01ba146c837051a22943ac8bed061e1db4197428d914a1d6413d828d05ee1c041a48ba50eb2229414682f706921c0413d847d14c10d264528759051a0bdc380827b17da523c2c28d27097e50f41a44585914a09ec3ac828d05ee1c04a47847d11a90a36452875904f60a349aa858508fa22cc13d8da28b0b02b40d6428d8eb2229413d9355291e161c0d5828d2a5259fa146cbed0e9609ec9aa948f19221a3c3728d2708f211f415286f903c6584ca1e828d19662b4ca2b8606851b523c2c38521051a0a8c0ad88c5051618e4b398d2b09aa2b1430e96cd28ea217442c921118ce348432a9375075e161421247598bea1d62476c8ed2125) (ReplayFast.packedGroup 6 0x196c33382390a2e2a6c0b387dd0a2e1144ad89687111e07240a783328473145c1678b8304711016b7c833284731514ad884930472223a1e6c79d1a6d0ef6184830b14d90aa63e6871f2f4d02bebd392151539015e05a82a91a9225742e58057077a140c27b868b0b9a151c228844f0e760ccc36d958d050e4de42e1405799fe2b3c6568c2319b6350405083b117860a3c31484310b6e3514af796cd1a66217434887c90fa2204420283cd256a02bc13f80568b6f2f0c18285b71a760d9c37687cd0f8e4a2a2dbc68b09ee1aacbb486d30586165c2db87fb1a65172e5a98cdb1a9233fc61189891a76172c4ae85d88b97336c6568b531786352461183212dde21743b58acf2de635022c3d349268633f2154c587016a30942e58d43077a17ec42788071a02172c5e2828f061233742f582a91a7917eea098bc48bd725942ecc5cd0779172e66e8caf0b422b4442787c92516350a2c3c5cb0b0d1736355850309ee36ccbb445cb8b962eac55b860d0d06118c3148c0b0d42547a2e5d3490b47216438f85a188c615f22c3cba3155e18349da884723fe332cb658cd68b0b1a84605457da8e25384565457ba8e25174a288aa68abb165c15e4549a8ba504c5e045438d3e4f4a27fcbdd060a2b8a1dec3bd08c62b3c1828bc288c70c2c1848a6e877b0ef45d58cff156e33f467d8b71109a1ee460595ef0592539c67b43bd877a118c6a48d47178a2dc442687b9079e0b24612446388c64d2442d88590f721c7c26d8acf1a8a2f0c61195ef059213bea738d3289b718742ff94cd29922f02231c61d19b63364b518aae88c34d94669443599b60c2c557441b815602b4a61802500ee17621e9cbb5060a2b021decd3f159635046a18cd70d3219ec306877c859f524492880772d0d01066568caf172a2c7c5f985ff0d3e0c2430840158082005416780b486370a0456642cf8a2a14149aa92610bba0f4c28a8541008759fca9481ac8083010400a80b518da00049aa935d24c217ec62a861f188e31bc6348b87151e10c434281dd0b4e2ba2020c015016a5d7405a80150082010c6a1411d858e307a021c0011a7e4d549ae8cd7268618a442e8ca9159634bc2a496d0808302d400a804100024d746a38d35178a04745684041816a0054020850500024d54021831b01460b3a18dc50526aa010c34f82cfa6ba2acc93093550c3a1414383885d10220b3c0d68c391b422f52167c1ab2c1e015cb3f827f2a525e0432340438a82150c27c8043111d028e34a86a11829010628280012aba4d549ae82f7008234fc1678cf116d6331c31680a2859f1a545a7896d177d01060208d47129632bc1de80a38dc633745e28ad1014634d2020c04119fa471c18d82cf167e047452d40418d3e01048e3831b077b2bbc52e8b4b023b169c3b74041978225b45a84015808231c400a80b52eb60472189d0f51df205d485442e789fe223a0fecb731ac5047605a80150082047431c963701921454b0a96a707a658843a582a3021236ac5c58099255e0a1c2ae814d0189047608e8d452f06352208ec4f705aa308c5a98313046a35244ae8d3b023a2d942dd81ef015e1b6c13585972c921dd208ec313052a14546a4895d1a7616ec36d8597259e193c401811d242206c40ad82e6808302d400a975b0081018e33d86be808301046a18041016a0054639851500c60324b0a81b72c42056c084874b05462e2c3cb82d5184a0a5418185ff1a8e2b4433d81fc80c7018c61242ab8a8a1b6c0b7c78d0665018e28a8063097e32ba031c30308c25142020c015016a01046368cfb0a2a018c33d8d3f09ee0aac16a8545019218e4b0a844b036e04241de816e85571a7c18180630c9a5c5a031c30300c5010605a80150082317c1558896862f10b40b842d589ee1aac31897692cae16ea020c04106060c5c16a863908690c5e1818587108e106c60542d586061a7c16a867b18420c5c23142d58d3e0c0c28a97b10cb25bb442786330ed65a9cb0a9637021205bc5f98a7f2e5e0262020c30309ee17fc28a85452bb610b422594e1109e2044a6c85970db616ec16b82d50082013457381b0897f111c3ee44358bfe24541ffc69f0c0e2d421d3cd0f255a32821b1cd5d1a610aae1858a8e813f4d0c390945c802b02d400a809f18e23504b98851708d64f7c67f863d16a6336c6a28d3b0d3232e4401880b24221c943c98c2303de49aa04fc0b5002a027c1558c6308d6319433d94d1109e201c1b19731161d0d8e6328c630a2e4f7c1b142ab88d633ec28b973127be18f428b93df2e6217fc00b83030a8a10b4155945d109e2044320859f19f10aae5a28d13055630521b1cc6b2d9e2f8a04fc0b5002a027c2358c6d2e62145c9ef8c6b06c631bc33d8cb92a2653421b1cc5b161a1a1c5f0409f816a005423583030a2e4b6cbb586190c5e18dc349809f183e34dc5a782ab8eba5afc4a9409f8606005c2ff8545085a027c33d86ef109e211c40892290c82167c60e87fd1699027e2ff83030dbe308466c8d3916a208d418983ff0ff9005600a809f1a010a362ff867b0b3e1a5cbd883a7109e213440388110f7215f42bd86412ca21afc1048363086a052c02c409f802a33fc2778015897e352425f8015016a350c6398303013e0aac69e85ff051a351a1b2c4311b710aae2ff88eb0dbe33bc494892719e61a8c33d859f074e))) (q (q (ReplayFast.packedGroup 6 0x10634f96cb10b21c7c0208b87015e0c0c26d4041ad96216438f869f299a02ba00cc255177d004e0098cfb0002004c06480190c3a2adc67f8c5f082e302a00cc041054e0ed42968019097626d40604019819201040098001062e187455b8bab19fe2ceca6686832bd20a044278cf7250e1dac30985970032094a009c0410192000415381f703161a7c296894f177e350456586830c1a1c5c060801283ef0004b6588590e3e0ef4b6588590e3e062ca66885924220004153852d159e257417380c1876a12ec93787e90c2607dc19480c08317000434f818b27ea2d3c6a08acb074f18ac419418b80020e9c0c543c790b21c7c1dec5a117850e9eb6588590e3e2174408876b00025334019cacf060a2b3c5a98061006613ba1c1d3651a650dd69b2950b16450d6e15f8c388687583c20d4317877a0f4a180c2d5292a2e3a16ac30505f60c2454b404180020a9c296850b00820c0467d831119fe0ef455b8c9b086e028416a4301808203241808bbf1a821a7ca10868300261c5a180c18b2d96216438f921128262b3c173cc712dbe308a12ac69f2826211c8ff8b4f28ce31b2057c42718e10106064804119f60a9c67f8bab0c3a02bc4278847102247fc12a926f04fe538c9448bf084ab02bc64d884f0ed62adcb798b3a808303240208bbf27ea3504a1094130d06213c491876b19522b2c2ea862b04aa20145a740418082062e5e185a32d95010615396cb10b21c7c42e88110ed61874a098acf008249bc13f94e31959010630e80412de62d4a064c18b060203220fbd52d25661cf493787e9270a059c1438a5324020dd41a240c980020c5c6398d4915a22f146a19215109e20441738b55019218e41e38d350dfe485c0fb8556862f0004a9688cf1a922b445e28d43242a213c98788110dfe0b9c69a8b55287623cc95987e9270a165c69e81670cd22c245a440c180a21a2c27d86d70db61aac92b87031b260302180c00106220ed42e28d4915a22f144b28d43242a213c987881105ce2d549378961065213ec30986db2eaa34d2173d5e90aba01820c5c001059e0a9c296850b0316350c65781c7086e0b5677a95d32341071e0e38ad0831700040c58310859f13fc185830914e9062e153852d0002142c167926f051258d4194804303165f12167c2f7054e2d545688d430ad232ba164c2b50e910afe055974501590aae01386fe854f02d415397bb00290a9e05a80572eb604520e7c59f0601071e0508cae822f0764be0411580ae005405a81151a92145408b873d24de1fa4b1b8383050e073cb5381ed03fe1514a4896d5005e10b43cb83af038e35046a28bc3184634ec33f96e6838f563436d868b0926165c1a38d411a7632b4300882707921f1c40141179a92145408b81c716fe2bdc19091c8838f2d4c6a08d4518462b3c1628321060a0a048cd91750652463208bc4f7022d05c668d82c5182d045e28a96210b760aaa08ac0b5002a015c0b8818f038e028c08b8d3f0cf60a9c5d88c1306120a3c16286f1109a211c3c3878f0f7247fc08a82c906a24a7c1cc88431686240415f42a79a7e19ec36f8515177e307c184828f058a0a9c69b82cf07fe1cf493796372d4e58d46548acb2daa5d0a167c321253e0d6c42d42a79a7e19ec1c18b4f0a862b2a08bc0b5002a015c0b881c701460b3c2e194d1109a211c8ff9281022e2ecc5ba96d9253e2ebc1c18aec822f170c05a801529a2211c8ff884f1022201c426861d0a2a0c2408b834324de073c13f83170a89045e18485c329a221343dc8787109e20443e485ff016a005428a8383089e0e9c4558afd115a0a3cafb82c9058a0d4459f85970b6216bc6dd82a7022e076425f85b6859f015c0b8861d0bfe071c05182cf05aa2f045de867b0b3e181c17b95f085ab02d430e85ff002a145418494cd109e204416a8545085a191c13f926f0b950b5618485cb039f1454b0a8b7d2d4d071e0e78cfb039e17fc0e388210e3e0ef4a7041cf816a015c16a81cf05ce2efc69b94130c4649da173c5ff038e127440f41c78c3a02d402b85152c420b9c216844d0896191c39d81c685cf02d402b851509ee1512167c057002a0b3c05a417182e202d400a80571a8634045e28d470bf6309434182c5109a1ee4b288d3d059f0e0c16741719a86005405a85fb109e201c4268bc50612340402b8515184a126c5aa80c924de0e0c173827f1a7a10b430d817089370a3c35386830dbe145431082d51a7a07bcb20857f093613dc8f940a38d3e028a1a1c799039e49fc1a18afd16862d04b6c8b4486874a7c6098c11182a17fc1a145cb8f32225493b941087ff2d3c1ff8b3a8a870c84315860d0a85170e33d8683176516de02c95d1163a0d1c6de43a78bfe0ef433d86ef108e47fc427876b0b6e4a7c5db8ac32bd25bcc1d345b78bfe0ef433d86ef109e1dac5ba8a7d2bd25bcc60792ad17e1113e68e8b451766533442391ff2ef10e0e28a96210e7a03243f4961503f2059c6d5837514bd0b3e05a8057059e19ec2ff84630dde211c8ff83832d9a2d521c1c5ff0cf6118c377884723fe21343dc884f0ed60e0c94f8bc515a25bcc16483cf195d0e0e31085ff0cf6118c377884f0ed62ddc53f95e92de6306c9568040859f17fc6a38b511782187418486832efa150a11cd2eb0705015e02b80b52e6202d400a80570a2e11ac54d976b02ce) (ReplayFast.packedGroup 6 0x182412b40218a4246b2009c2a700424d5400980af016614b422980c902c322a4b078c44819314b40098453015e02cc15f8f0d156e028464d40b38166322c21b8ccc816710cc64e40af804202cc05780c925ce000469f93fb00024d5463786e31a7232ac3af8acc81930a9c0578013004202cc97384d70a5a4d5422980c90316135c8f3838102c1062e2178ca882c3476c1b38d36819310cc00b91e6815f008400082a7016614b4009852126aa114c4af84d701922b440578cae8193135c3bf81f51951030626b835081670084059935500020a9c0098cd909ae004c646852d19ae114c00b893a816700849aa8021054e004c05984d700263374646976519ad02ce0008cd8804302cc0108baa80af167ca6892850bdd00860598bc3016600840098057018203240b08bc1177a1ce433d896f26e22eec5ca93650b2e20fc93441618d5248f45778bbf177a005c34586d316ee165c3ce88010bdd0326317952717821ce43248bbe8183004c5d180b3816633fc01080130166332c02b80c119f60c2430f94cd0866213c5bd859719fa169c2cf8cf719f218bc35786b926ca326a060c3090026015c01080b31996549c97386190d5233ec67c801708662dec2cb85990da61a2467b40b38042004c06080b30191057e296850b08a65f12064c057019235146a0843309ae19fc611884106a1032602b9427247a4b9c6a08b53184634ec00b843303de0d9c4c3915f2b9e4572059c0130042030402b9413109a214439187b9109e201c1848683016603243418d3f09ae0d4460f40c9a47a2d3c60f92e7079902ce40887d100ae063c00b861f0bfe10cc2f797590c8e5c243fb85970732136410b81c302be25544a8871d0e6e032469c875306c2101c20083b3063602ca0afc6a90d161b4a064c8070fa20d9c9338401080e0eccab140c18026336c010801319ae015ca09884d0f72057c06480170182504a0afc52d0a1614b422989371919032666c869909ae018c439859708c1030642788070d5248f49738c0519aa2cbc34593dd259d00860108bab00422f0c0108013018203241e39348819300845e240c197522e9c44b830b14d5028e33d973e8043028c67f80130042028ca09884723fe34042c38ccf2d9a3332051c01300ae0304051802119b6351433f934910b61ee426b8351184503060518d48815f10bc96892c28147008400980570dbe1a0c18480a30d3e20543f79413109a211c3c387b923fe48a49a492cd0e0e1c2c2ea862b015e030426b92690d860d44299853105960b340e1839717c20a443e582e50a9a057c0b081731112237c03287290fd61c6c0ed85b28183316cb768c08815f1a0ca09884d0f72213c987818f05b6336426b92690d860d44299853105960b3419381c3072e1eac3df85b30ac2237c39640a38026015c0108683282621343dc8d4709ae0d4461240218026028c0108cff0026028c0109413108e47fc05786290b0a1c1a057d413108e47fc66692891805008602b852d015e030429080c9004234ec6a088690b2e16641c140218042015a060c0af00ae14b429080c900ae4d2442e87c901823504314934910ba20449b18ab3086619042cb868b10be1c8c35587db2e09030629680c10866114c28591e8819302bc66d40c195be4b0c66240af8d062054a09884723fe4d2466b40a39a0202bc0098d4900ae504c4278811100e33746a18d3d0bde028cbba8597057a32ba057cd490d06004c02b9413109e204466e868b0d56350c2ff971d28925d62051c2a90b8100ce1c082388027134400940198cfe0d42009c013003200cc5d58d0101462adc18280c1015e34fc63287a5182903061878700814734040518cfd015f153c62f40a3956e4d7c18783432a5a07a464d88f719ed00ce00c80131a0200cc5d98bb505062ec2019c0190026340401986950cfe33ec47d8cfe8067346c69f8683014623ea00cc013015e006401982a701820bec1828acd151e2b2c26b935f0be500ce01982a7002602bc00c80c194de2f0439c8bbf0c3a5b2ca3a97650c0621745dd8b95102214241ba4033854e004c0578019018200cc06482a7023a19fc26b869f2d9651d442d87b90d7e165c9b2812386c631a2064c2a7002602bc00c80c10066032408ec11d18d9032626b9765074903069af830f2a5a07a4019870109ae0d0c0608ca9159623dc69740c1a8ea5d946524033806634fcb6580c110ba204430e895512a22b3463797890c0614241ba8d3081835b2c42e8c6f12aa25445668cab2f1208cc3478437024634c2019d35f061e54b40f4870106862b3469888f71955006600c803308c62f0a019c2a7002602bc00c83fb1782135c29680c907822f0c33d818a803300641848305159d00660198013015e0c4415380c109ae14b48d491a517da11f400c85570eda4832019c013015e030415384d70a5a03241da83c10cfe135c1fd818b1a825b2ca3a885d1a661dac4088613097600ca0c5c4d70d3e15f444b87ef109a25244a685330a621ee43a840c98a160d0c02191f081832b341828d3f2d96216438f8b711a8902be0579355178a0a9c00982cf015e351c34c84d70cfe350c6a48549079e546a057c013054e071c057852d04f602b46488f0d195e10dc6a140af9a8e135c0e38f0f2c1e0afc85e96bb223901060e38f14804314b495240198d3e0104a0180190041)) (q (ReplayFast.packedGroup 6 0x132432d83f8818700bc004801309ce150428183330a8a5244265839d2ee610440db4073a27a086c8aa402f80260024199802f00e627a4062408d873a1292039c8b31c1e06d2017d32b08ca12640c794912f4606dc0d9934b2a52494426584cd028e01fc03e81370d6612948ee8d2726fa227c0e287570fca0724b53802f06fa160c233803f104a137c8fa40098026146c288800926aa114c199832f2c6a1a3c232830f00021b94b2e8073116609e40b088ed0356280c3c8808d0316212434a86b305961874b8940738026146c288800926aa114c199832f2c6a1a3c232830f00021b94b2e9491097601cc0ad81ab24a20a8c081874b14b201fc03e8069039200c414d926304b6280c11f84c10cee1dec34981ff23ba09f493d85dd0c320d7c1a182cb237e450c8f38f8520ce474c8f791db0426566a039c013001212eca48851b0a224d542298333065e58d418780012cba12640d781ad11a21ec42438073012a349c15b83270c7e3bc48c780a105b902562fb817506ad01ce876903d210e44041ba911b22163b3c86e80fd0076038c1058126803705dc7da40098026146c2888333046e1ba41978009096213a427684c7003654a44f482e92cfe2e44285401b8026146c6c096e1093a36242eb4009846e0cbc17b86e900264cac232851b0a220ccc13f965d0932063c26d8095035206ac0b282e905d6030c52c801b1a4e117439780f500e604a40ac826726720ecc4a3937d139e071400487551b622a92094c1ab03520ccc928807f026e04a40e440738a1601cc55491f1232a0cfc35d86b72f5209da094c0130a224cac52c83330932063c09483f106ba4ce4aeb846082530f0402a84650912121c26088090ef609f48ee821b26ca0b9441291f520e23e3c4bb91e281eb355c6ac809f19c5030e28d851101ea131c925873502360d6200dc0130a36057c11b8095035606a4199846509b60cbc9958499031e0dac0618159128e49cc62282672672006c1cc843b02520ece11582a10b7e26643bd412994b201546478219257a1d1c094903d10363f32094c129139d0e66009932b066f34fc26c8bbe84cf0d74348849281870dac3b197c5035629641e0805505d60ba40d486e92656119424c818f24a21224243807f00d204dc0e48d690982202413e86b30436477490b8887007e030c17282670866264429791f520d23e1c2d58d9d024d099e69f8d3704ce4df2172d14323a610048f7426780aa14bc8fa8f870b4a0eca061d14104ce084c8e540958666004c23284db0dd24cac28d85110932063cb7088b3035a09041f994910912121c28592630dfe23440d783c107021ec404a82f50cd20a64267937f05ca01fc0e495d701865bec01f803108820cdc1cc9589104a47621ccc35706d617dc4928175207a4df41cc44db93d203c4b1a94c317aa12fa26cc2c5183d09e6009851b08a609e40b0425784ae2bd225fcc570cc65482093c13d024d12ee372848308fa1d846cc44b5a6aa114a255cdcf1bf205cc704449d802612c423e8e6518fd0d6623284e90fda196ca5483f906b2142a24dca87152a29943ae8ada84cf472c8a0834f236507ce0f99175229a099c7b44461a38e0d8e4ef906b232a47c41b191f888bb25c448f809f12e9113e23d967e8883440482f90b5237e14bcbfe442785aa0c4a20dd355057d101e078840683ef11940fb44178d16548216fcde91bae38d416f8e32880f0324b1c440184260d3a1ffc0772b150e1e58d8d6720990db619c83870f7a0db20acc4ed02b10d8e35e836287a7524458b43cf88ca133a1e6d4c304e90f2622284930cba556a1e3c1532f590e0e10a8382878b132c26686b306f90ef6374967a828b232c0a243b38e3a11043a083fd236a04a4830435184ca0d421ccc13d06c50cae9a5832a87270ecc75e4363856a1a320a3c0ef034e051a193cd27064e0b1460c4127856a049a0fac4b50955051e0a384ca828b05143b4813f1f2100fe168836323ca0e4c8e74009828607143aa87570e8200241cc8397072a4c541de812903e900263f2814316561cb426f8047001207d401f9056873330041cc812910363fa21ccc3bd073241921decea302fe3e721d9c3b31d0605d47d143b382fe05cc754438384123f721bac375222a0e448814375872a0e3c88242d1872a0dd20a1c96705a2050a01fc03f0eca3e6c0bf8e9e807f3f1c867803f206d0c066c78dff02fe36fa16ac30105aa1b021c0c1490bc500be017802b06fa0c1603f811a859b0b348184279860a062a0e1c80904f1051e20881c28287439c0a181471f8d0d4673c83511ea10dd61c7839723a90d8e1c8839923a10d8687790a302e63fc21a8c17f1e490d0e229818b0e962ddc5908d6b24ba5b1a193cd27179e2de41638b8885cb03bc92542cb8f22023458182cb0e0e0a44163885924220b941198a7e863736346fe43058f220234581869505f625b416383c516090b9e035806905b10b3e39a94a505b10b367ca817f1d350b2e17d830515220f442198a8c857b087c92e42a98a5e0b7a046c08d08b90a9e27584650d5a1fb40b38d9484af2da45828b5f14c60a3c3ea425588ca5a5cb334239890a20220fbd49108fa13320fad0e71fd605fc77741db872a01620e3d52d0e95062e0c5969283870e7422d418b8a5a2cdca1640c981e2301a059d4f5044e184c29e40af83ba) (q (ReplayFast.packedGroup 6 0x24292852708ca52441978311097605143728029011e05ac37b86f9007e0a2431c8487036e49e424c83fb02be234408f88250d7a058469f8c950e1206c201fc0090a4a149c2329491065e0c4425d81450dca00a4047896b26aa11c401f411f9e32449c0ba90c6811f106c188407583a6231c511403fa47e002429383fb0a4a05ac0af832711a2058404a83810bee0d5c3e08f5700ea1e2481e4029807e00a4004808e807f0cccb7c833303d60bdc9c3810508d20094015802d02a652441618029001205ac10092e7078e0b64a9b8081040a08940fa927b26aa1a3c11d835f00f629a445088870a4614041bf8c1f007e2b8411b80cb04b628b454c8ce1050a047c81e42378e12357c0e142018666524401480090a4a07d49aa84bb04760f1c292849902d6228451688f11272121c16884b704ed07d618881eb805200240b581d783160c4a0e9c7c51411070e4e18a4512a627ea0dbc5bf15f65a0489d81af80fe017a05dc9a31366268416389b0812300240b581ac811f05ac459402986665be419883330622023c01486e7014e02b430a809117f21c4a048d2e7004e0024373816b0bce30e418894c3001205ac77686f707d208bc45a85bf0e12203c516408f883613941888157066901ee35897e7131500a600481af0622106ca61816b036e019c05680ab2ba600a401380250122023c61c807903c601ec18886e500121494293816b0dee1be42328d911132481c407851f1a7e34dc25784b30d2e56f438480ba836f4d5418841b18b7e074a0d7c0090a4a149c0b58335035e1bf420d8b571dda06c415c943e836316fc40783d111b106be19a800902d60b5446c81ab82a6139416c4167839a49f40f54165947a1af469f415782a60b620a2c3790ef503de20985e08177002452689c313ae23e44fd4071804a4e1c1e440138fa6059c0184009817603dc021801301ee01c4004410d88fa031205dc01301ee11f400480bb018a01c60008342802701c400984eb01ed01c600480f7002601c4273810c8257500c46c410d821a52440ab812b034e22ca095c15701ee0514021810d066203dc00984ad02565754027847b1ad20c420abc009021a5be4a4880bb12f1043607b810d035e010a086c1ab009a03dc23e810d01260cc407b8013001211ec27481572df20b644cd822506221ba40b2872f05d20bac28581d703ea0d120d7d4c30355043605d810c835702ec0db416daa9e0cf444d40f7801202ec07b816d249e03120b6c0f7116602ec6a540f7a986004c07b8009028a4d1cb0782dd2df1051605d81b481ef02ec0049491249e530c0d840bb802603dc05d8009249e0a9c0b680bb01ee004c004924f05ce11940a284b10eda08a4198844f1ad1051605d800902da493cb3f816d01760024009924f035203dc14d82790652119417396f90a22142c1339523035e196c3f6924b0026002405d924f01ee05b417381a9053609e419484650a22142c1339523035e12141e081ab06f605140c781c305720154939824d188a08dc165803f118a1f6469f852f06a2095a0d7c5110a1606ac1bd82eb05d211940d481450e5e059c0b286e91ae2130424986b312260d641a283dd271a075c0d7821f04b6080214dc46526be1a3c9aa818d24460e6c33484ce84f3002405d80cf02db02ec07b80130012493c9a382a72df103de00980f70d5a02ec004924f00020c4416a83312b722c64180954f08f212142328445109103de00980f709d202ec0d58009249e144428e82e72df21db40b6873f06620c449aa8278835f09345958c45118a29ec21f834b050903de07b83110dca0024194801301761d2c0d5924f0a221474232844526aa1a3c42486b32a6e09d413c40f7801202ec6d780cfa49e049a05dc29b0026002406781af0dd20b7c28882e50dd21ab416b800106525b843ca8be92a9e142c20183dd264a0d4cc0080f701762382172c0130012033c0d786e905be0a6c39942df82a61ffc20141af835e033c14d8001110506be00980cf0012054c20187ff0dca0c4416a8e38819f0a6c0098009019e06bc17384b107e622cc15bc483122d06be067829b11660a6c00984bb08fa0c445e840cf853622cc009851b001252449c38025019e1cf4b7c97b6819f004c0048153270e009416f82e506520a6c28d85110dca1a3ca4881af035a1be425a8a69005622e42438571110e041428e96f9078e0b64067803f1142081410f825b2b3e582c69f84c11a6e0adc570884b09ba2e72172c2d904520cc216fc29b0622109a14dc2e50002004c17282df05350d0e0ab82d900f2368a172c2e500125be46d1433fadf202b2172c2df2986004c00482e52df202b40d78d81097a12fa172c2df0622030a16fc013001212640c79491270e054c20d84e5004a029c07982d909d6100c3ff86e906220b5499e82de854f0594153954e85bb119420b42cba1aa449c107834e801b036c00642b9845a5f942e4429b8a2222cc61c84650d1613ac13ed5210a1509de22091c284b3084410c914a846f096488541c58572454a0c5c18b2dea421a0c5c17703063ae20afd0ed02be42820b0c36f1be5057e0ba8ef0810f0564adc808721d9056699690ec828f56d40934129986205ec8434127805e0a92061c2d511b100be4828ecf030a3f32004c0090666004c01784e70a82140c0619635018903d6232839d0746) (ReplayFast.packedGroup 6 0x6c433285e709d65fc2038c6650cbe1b5c222924f2fc217c4339807102fa000462640718cca197c3698005068e179c33885df00e207a20a4c14b029237ea0d8c1b11cd5071602480471ba506c60e2853903610716332865f0dae07ac0a99251038907ae00283470ce21b720e2c5f1038a19cc17a41c58cca197c0e28e650a721b4c28197d7015907a6beb80a6838b07140be85df24c20c420becd8d063636140be8de0838b05ac2968511002906c633584f70e8506ae78e81851ce1056601a8eba82af2b74bec8ac680db01b403597b4826f46fc29791c280af19ec02b40f7870e471a067cbdf056a0712064c2870f15025e04b9405183d0296150880e812f307cb9689fa80ab040cb3f4029812e01542f886730052033c17a40978052015409b80a5012e487c064866326ae03da064c6e92e8e0bcc2f693e301925bf2052c097061e00a204bc097026e01540148823014a541207bc0ad2c6a5bf204bc15901ee01540148097057e13941ed83ed2d061e140ab8332812f00a402a8159026e07d407b83ed07d24b9c1208eed001206ac19988b9036e4e342b6880f012d06ae01486e900aa056409b81f501ee0fa4a2f82411dda0024a6180f126960324931828b0392315c0128635045604b4331856f0e12025c0f481eb086622a20acc02901ee015410283ed07b60bdc00481ab065203c40ac84e50a4e25841454159801200a407b80550dd2032430c83ed07b604dca61815902ca066c0d889612b8906c611c8237036106ae02a833303560ccc09b80290482015407b82f70dd20024a618165187a066cb7c879b0c320af41e6814f0361066e37d819b032a3d12102c50b01ed029605296f9065503de09b8b57005203dc09b805528be08149a581c9004a046c61c420580aa04dc19996f9014e00949c38c3883eb02b4b1a8404825719a433740f7801200a43748055026e530c1ad852701ee04ac2f283eb11d20bd429286630cea12bc246412b801200a43748055026e530c1ad852701ee0ed417b83ef001230e4a4884812f8a04aa0f5c1eb146d074e1e584b882bf27a49cd8a8a826f0154067cdaf13d10156067805480d3367c70381751bed015602a80290dd201a4959873305de198c334829926fe4e1c592409589124dfa034c009026e00a418782f700aa090445981ad08fa095c194926302be234401f823b00d225ac0fa92e7090e477408f95d1147901a64599491035a11f4468815f0dd20b6c12d823d05ea198c334937f00fe0254263841300d102560a58095207a074c88080fd059101a6034807f08e220741dc41f5847208140fa82c50d76277447d89da84af00a402a8137061e00240d688b304820ccc45c8153078e4e1cb7c81b7090e047cae882991336025c51e82f5114217b4167840d0b2104de12b813684b35be453b4257a92201541cf424d87ce158a11dc9e71a4e0b144e9423984721a6c3508a50847327b434a89f0846f07d410282c506422772102c9b713e227bc1d389a084033ba484d41f5938a29444d883a7149d04de459805580aa033e33985f100520bb41878e650a161d8c2f3866500120f0438980050a4e14941fd840d09325564726405580aa033c09b4145ab6e4b1414c9384826f0154197409b86120c2c4cf405580520ba417580092bea01540819251249e4b140b4809b026e122403e83330392243437485250a4e13044b08639103a109209bc05524a2002408192c52a52493cafa802905d601f40f1813700fe0ccc0e4890d292200242928527238e2a2c24c8465028a171c1b141eb9a4e26fc51c89ab12e628d20f4c9b91436285c50c89a512e6284a04bc70f13ae28fc4d78a4b183e00fc1478968812330044bd88e714aa05fc73b408787c20f5c1de4055801257d4014830f2cfe142c37f81e905d202440f5832900aa4b9c04385232d524ffc31a865b0cce0ef41f38493002e34fc38789d7147e26bc522803f271d021e3588465131608e438940558a1600a437480090a4a149c0ef808708ca0ed40038055258a56dc13995ad083a04241f388db092501560a18c45150a2cac02a81410b7e323c12c839717261cac7e6937d012e43520f5c3330052077c15c88c483bf00242dc4091801200a4187967f0a160f841eb83bd0826149c2918091059e0cca095cd27151628dc51c8cbf1475030e061812b161640c20e9c357217904a68ad8beb20bd006e46c812900363f320dbc07f01020b620d8c9c7133a2724b5189c482cb440480281732169053e131829f04c209940b98f46825706640ca901e818743bc8288191214500fe0ef89d6805300240b58029007e0ca40eb8029007e08a419480f101864b9c0ab80a7015a009c931812b26ae5dbc2de412ba98600240b58b570a16485c095814f0e1104ae2df8a11001228f409540c3805203c401f8329001205ac29380a7015a00949c38b5707da030c37293570cbe101c31c85bc818700240b580c2829f053c16c416181a210dc41240918a324d844b584c6811f001c00b403f807e00240b588b3065e00a40788da3062100fe197808f01220cbc18886f90dee11f4a48803f25ce1b94014808f05ee00240b5815f11a2058491b93610c6e0a243328523192a1c2424381b724f2059408f416184fe25ac8ee811f090e4d5435e92790952349c69f849b0bee0284068403f865e023c004816b035a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc6c187e110523692005cd49001618746a0400b99fe31c40058bc2828b15140a284870349051600281450dd2121423a818f033214340d58a8b116a13146b8832e83571f5c202936c833b0bdc01787df2dfa09220ccc487031e4aa4295960f151649cc0ce841d050a06649d38d1e828b1ba42428475031e05140c2c0050a1a1ab49958403116a0cf42674145890e063c95482a105ee0cc43ef814509e222c40d581a303090a860028487031e11d424292a904ea36b4b0786ab107a49cc1428cc91a3e24f45714275831e0cc43ef8145059a13c445881a3035508de11b8544848f09d46544237848e08dc02c4263831e05f211bc487090a00140c7816b046e12ac459817d098a531409680770159091e02c82630a89020661088e51816020412342638e1e098c6578bf30b9e1a0c5ca4263890e0d1c150884f108e1f248ff891d04c614345d18cdd0d8a3012131c2a70612093c0c78262854f2f14b658baa8543118ca2840678c4e0d9c19d812103de019a14fc15d18e1019e32b8066802754b4009429b8646127a149c8590e3e1522144c31d07850a161918c2285074aa45454279993e2ffc64b8b2919862e7c147833a820b4e1c08282ee84ef279419089bc823b04746a14059801201620edd79119b9020633d94d1109a1ee442788110bfe54744ac8db91aee594402482090872076a02cc0591a82020402c8d3f0cf632a43058545145a1c3c63683030dde211c9148909183d09d669f867b26ce211c8ff94431459099e33d94d1109a1ee436f861b0b3e0ac44ac4247980a543460e41f78cc619a40fb930c840f081c6bb96d90ab5076e0a581da80b302042968545048e255c6568a311a8a256c30082670932143c2868d4919b65b34218885d2236479c8e98811037206ec1c880590b625912133cd45195a151467f82750a56079c51882670a8909d62898cdb08620ec43e792e71a75099e13381a5255200140d28a8b04ae1f8420f841908d2049c24983bd0d22185a139c10102f9091e2a2808104e6143c2868261048e05ac1cf94230349098651782831465091e130930d0cf21a442318617034a00142ff9297077e583c6228127077a186413a85cf048d09d6657843119b90986a11826084e71514139851325ce09d45178a01141e0d94515427584ce069412cd2a9151609649b642738bfe09cc30e8275145e5f2c4e8427584ce0694954824f15161f8401742739466098c133c10104c1098e519817d1a0228cc9548c250242583c0ce4261951624641cf40818102002413085451a82307c2dc8ca9145a2efc636860b0d06057417042618a8a350c91e8c1f195228b46a08bbf169e182c387831f2bca31b2040c08104c6002413042638d161b9c354826512350986040868b0a5a098424c86ad2656054c131816b04ca398c7048e451cb637e41c797fd2922377a132c0052771098e00286e926fd09862a280810202098408192c5151628cc518824f05ee493c197426182020e7c519818b9462093c0c583090fc21c244e842458a2e1512040c68b261a0204296846b022908e642b800501da0912040c0810dba001423486670cda1a2cbb485450da608e445a859704ae28c42ff94e1109e204451994f71402591450740818a8a1b74333866d0d164c34bb486d3010211a411c824f1462095e11b92c51515093ea70884723fe4adcb65858484730bdc0178645003508de45987e10e1102ae056963500f202aa103c9d5135a2814b7989c083e3052400141c58c3a57740e2927e83d758d445941e9a8ba28220e2c69f13c502f68128ea102ea40e2055c7e1015602b413a8027017906ae0d58f4a830b3e440c28e98836306c4398908503423d4a0d8c73121f9069645981650fc2066a0bec8b301eb1f8407a415783ea22ca0a6c663114905263f0809d03a903d6384809d8266493409a4081800a1b3445a4069810201a2038c3a901e901b612d809c80d72c8c1a0406980d61cfa033c6a3094d01461c5890a803f1a2c0f8400b863a0692002ce65000a002c00f807100da014c02786650ce215442a984d319be0a4c49a892d125e166c734401f80d2002e2828071000a01b40298051009e199433885530016134c00f853f05265fba00fc5e7000a002c338866509a614b438c854508fa140c0338115003d002e29d8071000a01b429c81492fa6014c028948300150526b8c807100da014c02785510aa624cc4be898d17a63772002ce6b000a01a60388028800b001429d8e6a800b07ac2828149000a0534a418068829b01c42a88553047216fc0ab406980d208da0a4c005088a1fd47038e3702ee37da034c55100e25e92002c17d0a5a15140f48445049e520c194814900d2359452c81c5029a555c24c84c30362001401d8e611c265f7c71841c5a90635ac0e2817d00e2001401d85510aa616fc72e820725e63982034c1e900d1093e2f886730472493c626423980e215442a985bf2fd107a62a2852d00e219942f385510aa607a4adc87130b7e1714be9823b02d61c3c11c423b8a22045211cc5510aa6291452596eb147d002e00283470aa2154c56e800a846f00142a88e371cde367c1278e12840b1a8cbe84157914e00141a3855102ad07ae29c8e6a836306c44098e1483d317c43398c4c82930524bfb8e028363012c0228da682fb00141c783911c9d01c6735800900e2) (ReplayFast.packedGroup 6 0x460c04280530a5e0e5415484990a460fec38683c1057d0446004805328d60f2c0888fe5030245bc116c02902db1a2c0b6422388e6055a0cad0e30022493c46b4109882a088a029d181032a014c824804f09aa002a029d18100a645f429d918280a704248bf8395045a3da48718085230214b4005805322f61284a608842821304248c0422da3020134084800a832b45fc084c539230502161718333010a042484c819522e907f6116899883e300a486241e780161502040c539010105b60f386a90d5a14920b4c17d0269053e21588c308410526b2e80b4828f186c34e413183da037613f834881930a44119979a815b4b3469b40a58d5a1a2c232815680834d549ae84f709ce14b4bdd8015019203740208a01188e2a7c6528cab172a32bc18e87788083139c27b850526ba4d54bdd852d002a032406e816b014a010426a84e709ee14149ae93552f7614b400a80c901ba05ac052978513522a3c5668ac7063a57aa052d5d32c6a0afc05280ac81bb350c5168c6d19522b2c5df82891a5d032600b8d3f183e28b46368acb177e5c9c69740c587be0f540b2400f81ba0ff4007408997b631ca03ac539001500f604490c4805f002c29c809f0a0611f406480750dd628cc062802f007a049a017c2f7005d031605580c48193501c45e87e1018902f610f962680eb4f7c03a409f89ee002a043c6d11459002e282800a80b3051c00d400b8016016404097310a7659742b3809f01de56c4b438025010e04c204fc53b111e021e2819720810302f4040800b00b2021c29d936926b24f7c04f816b14620754a1180c907c622ca064d72103aa508c06481330cb6095204fc53b26d24d649ef971f0e2a2a6cb0e92a90cb6027c1ee822f0b7e07f44698a308193508c099812d00e24e5205ec08100160164043853b26d24d649ef971f017a05ac0d88074817b4f7c54d92a9117a01d204fd2030bba1c54333865b2e424f7c54d961d252e494424983a3115e58641af4087801614eca1380588103002c29d957300b3002402c800b010214ec223845107c628c48928f1702ea053a040c087017a0164005853b010228c2043c0bd010e032402c800b085a174c5188d45195a350469d86010b3e536440f91ff013d021e00580bd0a76140c04340bd801601640648cff146214ec61181210646052428180bc82930484954905a8193352402cc50300b1026e9cd833280db0424963939909e50166005853b0136021c0a480590012091c29d8009085a02045078a2f13ca2804064816d0cf6213c48787c90fa2204403689bc81035c840b486d1284601c446488b280b3002c29d809b010e11940a4852d0ba60024123800907f61264216816d0102016461086c5178105b65178a011b7228aa040c08117e505a60b692c71179052604d800b0a7610b46578d430292021c6a341498cf636e49b38d3d109e174c3e4845f19b9026e28181490a5a04540b48a2d0136093a0b4c00b03e214b408a8169048a0984516424582d2002c226844b029214b408a873b0db6165c2168a01145a182ca6c88210e3e537c1974169801614b408a853b048a56d495488bd012605a408180c4848b09cc36841f1ae4214b408a853b03e21b44a11812f11660094a4241f182da513c45e416d81de4db20a4c52d022a002c29d8d0114663094090906f255202f60a481f1020202f208ec63900dd021e043868b023a226c995890706e1021e995840307a616ec0b64005800a021a0b3c00502cd0256002809481670014059423b800a0ada11bc00526fd081e002879a83d7001448b41e9800a1b1a0f3c0051b59077e0028c94838b001441a405b800a016a0d5c00511690676002896083330014b16418b800a09b2083c005020d0616002949882fb0014a624165800a17e20abc0050ced053e8629125018a4db4a11975e823b2c5c201942302d903269b394cd0cf62762005c5030015027e3f992cd18825b346b6409d8136027a048c11d1a7d016633d85ce8017002c122800b00b2143c2a2405980b2151203aca1d13ca28ac5168267145d016602c8075012205ac243809c812301d402c800b090e024404ec17d146102460488a310a26121c04e4091800a4aa423a84850a264f2c0a784870d5248f46d6938314625414387827904ea0614048407580b2002c03a85132796121423a80c9029f1abc31792450b2a1d4c91b93be819305ac2438199116607ac0b287e1187a0ccc05593fd029e26f204ec70f02fa4aa49738a8b0fc21f5c9b68899118901d60c580590016144c24392e72c3a055c0d5809d04b201d204ed2e70c6e08f4064879e80eb055c0ce809d109e20443b5884d25524f2ca10960f00ea28b4939867b040d062e002805900161aa437393250532246ca8a8487068e095c500818b038a247451641c58f92213cbd389d08317144c5074185886210d204ed45103d100be518857b108e47fc51682770389002e2a2802f00b2002c2438311007a1cca005c00b00b200bc04e848702ad027624386e9034a11d42428185146622cc04e818b0b7100be0d2816b00b2002c01741a58a5a08ea017c0052c1e121423a8487005e049c0ef8dad0d2606945188a3305264ada0d2c6e9030a28c41278a32833305ac24382628017016411b800a828b053417a400b8a8a05142428475090e079c14f818f02d6002c0c28de31b6e)) (q (ReplayFast.packedGroup 6 0x3d61da86e70c6a02ca079c35d242e184c348913b2cf2017c03b82ab014d0336309869106ba44ec9b283b507ee4b0407980a70756009cb2f85c680fb555421484a101a9017626f849901690116880803728460114513807d032e017408180cd0d5a54a408d83cf00ee5544a358e74819b289c365805c80fb0f2c74e405d8d9e530c77f4045a84600dc35a8a27008a017403e847d220200d40dd81b90d9e4704927918b019a03d410a820b22e6456408cc26f2b6d03361ca838b237603348db40f5808e06fc41d407da38a017601b9423144e017408192c511f90176081948d02d611f402e82ed249e053202ec47d249e08ba022d0330306414482c924f08fa08bc82d40378356063435a8a27023241f40dd81b900ba508c7d580b9016e00dca618f3d036201140c088b701ea5454099813503260fa403e807700560094855820726960e4492e909707064bca02eca2720fa06e40dd86b502321b44384902129863ac405c8035215e017410081c102420e14084847d12720e54b4541c18422082c845821b21290486023925b0242138c23e968a80bb408402386b50912054c23e8477090e0704b4581e92156017485983912602422c12e87e68357289c0d580b9284644040c881751d3907063348236837f048427141ab944e530c0d581b10e12060409983ff026906aea118708831b00a4513818d036104663748118831b289c0c694c301710636a1186d08303289c459802900021c2425984bd0d1609f4477417b8d1606ac995417782f605dc0c08faa82d305a4191831f16b905a65808325185d046608c8dea82c3379c459411daa264dea074d65d002e145c153854081a327740ee89b2815705a4a0394232951028e234829902ad014e1da819c8027028c00082d32f76187405593fb001214949af80130b7e0c3c38082db0dd62254158870710ba216c42f930f10221ee439180d1031a19f42d393af08fe54242af91ab1032190401d824712860a7418680e9111a1ea402940d19a4e28bcb8a8caa81570024009800105a6225424c935f061e1c04bdd80a30c3a02ac693870710ba217c3e4880710221c8c0e080d10bfa349c30e889529d6190440c8bfd19821e4413f8409252a2c9c0f6811c81a3349c2d58a3d01a205842d48599127e14d42988993037d070644a861d0e0e217c391885d102230d44bf8983148232ec19194e3086e53ac22c82170a6a16a40dfc1bf0382514a055c00105a65eec051861d002622549af830f0e0202ac383885d102206366528d211a5a167ca7540ab81460b4c187826c8147004c00082d31a7e34dc31180a30b3619f419b849481474d7c6974013861e1a3c05180ab002608ac10e818c802702ac372868f01461194359815705320a5c187935f00020784009837703ee1fb427484ed287a0a140fd859283ef4accb7b82f083c34d7c05180ab0dca1a3c23286b302ae0a6418787012f7600049fd821f03c2123498681f703d60de429341e18d660e6c0f084cf039204b210fc6e50d1e028c23286b302ae0a5c9af80ab061e000427484ed287a0a140fd818d901a5072055c6e50d1e028c23286b302ae0a64187935f0002541c2ee832d0d6611940db82b9270e50742c6821f06ee1db428f40a3861e5eec38095070bca17749af80010156028c9c2818d065d07861cd963127a1063633a8669148e0ae4927818d07361632051c30f0d1e4d7ca9695070bba00040518669244502ae18782f0814754ac0f0858f05720e84aeb8334805b00b405186372406141401440a398de0f049d892e7015631ac2df80a30b36167c63e40a39e260284547402d84c231bc63882a918aa028c633973126d24b9c040802c855331bc154875b18cd0aa613082a909a205ac1e0852d0a16135c24c91f12186501c891906b032227d2154c26109ae31c433d937118a909869b08c5e805b31ac1e082612e6200b491b875b0cb600cc5f289f505523152016c101280e04d409986610922123c016807f27e10986b35846509ce1ac428797bf04c10ade42e96cc856b273416389ca82f741f40bd8fc0856318042fe8ca485530484a8142a7acba005c00542a18a2e079a03ac6ad0d164cac13288ee809b013403a41e7809a079a040c04d010100be026802e80170134005409f809a027a009c04d0025016e026805a853f01341b44293809a365a146c04d1b250a260268d8a850b01346c44279809a2e2a13bc04d076d09d6026925880630134018408381060136026800910d9069628b81a480b3016425c42678c3e0a32026c267009902d605a8a26815b5b2c0564273a3e6564c8f0404f8dbe08c42ed404d809a013c384426d8bfa1b22133c18f2645098e30f95c884c352a49f7848f09921a441cd42598d4a23320a7c83d029d095e309961a84ab20f41ee8db4849f010c2a342498c721e7a123c2150432190a122c001005104de09b9100844b440464190b483d707acba94195a7f600a40b5845482e700a49b44165814a1492006c1a30019052e1d5807708161cd440e841302c901769c3822500b9044632d855480a70e540a5872a8023438c0b9909900a645fc8c0847d002204448c14173a302014c8bf847d02e63f92042c0250609014e8c184d50012014c0428ee711ae06540c1916f005208beac6816c810b46048c18111213230ec776917d0012508c82494c31ed2) (ReplayFast.packedGroup 6 0x22619495808103014460f404b8daa4492020d2fd03cd0086004801300424d540008105005900860108013005a010415a804b058a0004014802d07821c1400080bb0142465c19f8f1680972794020c041009600b418e802128aa216490895e116ed012e009804117ce000401481bd22490106009802d0e0a01040b5804a808300b43f9885f0e465c540098021005a0b1c5c6817909ae318c1e08013004200b438280010122311c21b82b70c0200b430e87050042000440894d90b2e169c2cf812318d6125ca1f83b103b500ee21786252b5100b6079803b005a34aa01dc2d300120004296816b005a02240f8402d81f20104169802d17ca29fc05082ff00122ddc04089e4805b010405780010a0a032407c810b27be043c02080af0a0a15641e082d3000216fc016843723de114c77684d102d6047a016c10b27be4da40168acb05fe00ea087c0210b4e166c69b410b808202bc2828244805b01040578505000200a402080f905a62a3c000802d162200849ef8c6b2bf6200c3fc969f170d03e6079804105a600040048029032a4da407c8be513ca2bfc53f8319031103e6079800100524da49ef8009032a03e437e82f70077002402082d30042042c6358b1113ea2a3c0f7803b0ece31b2085c009021624c44e889bd021e28aa085ca6f1592043c52e40f981e60004004819500820b4c6348a2912622b1a079c041019b1414057404185a601040669355188e03e465282f700024d7401493df26d22fcc65380f312a62c7a07cc6fd17320bec006404185a601046398c470ab2008400080f900524f7c9ad8c6a81f30084946850705ee196c91b8b1118da2e1c43d8a8e80834d545ca800900420a4402082c5153e122c4a083150b4e281a020ca79183e27840ae8040819b4d54657404185221fc411982f92d6500869aa801300020084014800901f1008634780012f761414020935d17820024057810b019a00846278cbb0f060774089908d16c61d12085c001015e2a9a082c3a51955040e0cd822481f7508c61c40f982d6008486240f583e601444db40bd80f202f2079cb9517e60b1465540f18906088a075d24f0209039e0da81b1144d0396adb891081c3002c2a340cf8436033a06fd3630105035e14484ce819f1654afc858e815f0f0405781ad29ca002406740afac1e106c61c40818466020439380ae819f0c3c0b540cd8a5a05ac15180150a8e37349e240c982920652025c25f006d008e18880228093012c024915c817f14ec0a540b382ee0d82032c41f00c9028e33f889081030be4064407d809a142a034c07900d101ee37480a280e70694040406581da077a02dc27700b501768cb82b322c9016605f91c880a3033c094403b863e0c54588402385aa0032010ca2f02ba31ba00ec12d026611b4085807a8037530c0d6400f8d5a4bea006c00d001e008499e400d801a008c01d8499235a003400d801d0972013405a403b801e469400d9053001a3fe407d8051108600ec7b881a32335014600791a5001a0e5402c91a2801f03348d6801b001e00ec00e400f8042468c028800d054a530c7b8800f001205ac29285230c6a5aa441586a904f64f8a028c00d11b100ee0068023a9860a92007c01b20a600347fc80fb027212642578125233e1d1c1c4800e80430164006c00d117e4692006c00d233a121c8d4400d89aa43d48d68051001a006c829813b072200848b780f1004600ec8c3815300ba07f414f919f267a128419c97fd2b1242a41e0948e80bb46bc109820d00e5014607380d923463dc420a80b2807700340788e390432084410591af227a45540e58271038a0792010d0f501ca008c10a8021230d008e26a800d019a46b403e801b20a643d409d80471cfa1f9c1c8803b00a201748cf818f113a0072010c217041e082489e915500464e1a006c1d7235211f406b933d090e46748d28ef9019a46b400d90f512323dc400e802101c2006c829813b0019008600d9053081a567406f400d8036414c010919b038e4b9cae7919f00ca162c5b38011001a4552070d1ad019a493c995802881bf0fec206957910fe467a06bc0cd235a006c0eb8919003a03560048a26819b46b402691a8816738e407280df01b245bc77c8f710fc254e41ec83e50315006e00d91ac80fb4cf477691a88037524400d81270352371a032c13f094246748d7838d006a011c03e916f019a0d343db87b30f5e1eec06a84430ae615d42d283fb22aa02cc03240cd808e46bc8ce84a1027e0e3401a80cd0f761f8c27085ad0e3a037c87a40cd80fa45bc1c6803501aa110c2b985750b3616741fd915528a602ceaa580d71ee101f61c6803501c2085c394871d28a61ed43dd834d0b360352011d1af02c6072c2b282211c7203e40c2817d2152414c23481570046524c2c48573234a467c03e819121e9020e9b280b30d220d74066866d09260eb42f4861322760ed42e3954f09fa03cc041967901d610941aa9584819b03d403b80b3019a184c348835d22764ab49b29217039a1bfc01380a72cf2052c00495f5000503d605986130d220d7489d92ad26ca485c079967929860d5437f80f5004e029c44c954f2b0a108c004852481e70eac22480828167033428480f307c61bfc05986e906221d2c16a8dff1bd205d46c740b3a42e4d941d586130d220d7489d844904ea0ed4059863902dd))) (q (q (ReplayFast.packedGroup 6 0x48dc02b8a2c8043002c91b866726d2013432d848d2e6218dc2b386e701c20e8cac880ef08ae08fc0624017801648dc32d9369009a5c7cb9886e70156005c017805700420e7a017d71f001648dc2b392e72e62007431b9527145e00bc2968a1f10ce0574506886513e60c0c133402f80165cc491b9369009a196cb8f80170ace4b9c01986e7015616d200ac2850665002e296971f0016145c38a801d0029002e00592e72e3e159c60f802f1459002e074971f002e079cb8f801701c2013cb8f801700165c7c97395cf009a03ec2da80cc80175c7c00b80610016151cb14967e80c35c7c00b81e70a2e013c973810100c25874927820300a22792030d71f002e1d340f3404fae3e005c0308567031e013c048810280af063c02b40618ace063c027804d0e2a015e081801d02d5013e005807280774e6cba49398805f33ec5a78cd700ce34da011c2830205007600e80190ace1abc0118637047a5cc4030961d0139008e00c85670d5e1aa435880230a2e0a840748b7d183e5a1cb7c8056804700642b386b125524e0c54580190ace4e0c35892a90cd21abc354802305da0bdc0178057066605244f689eb04fe051c60f402fa7fa0ca492796f903e64d1c0a5802f2cfd008e00c85ed05d6480c006804d00e9007600c85670d5e1aa433486e728b22ac417a8a9b004617942f681d1009a040c07d81ad27c60664b7c80f480331ac401d80b50d5200a49b4818f003a1b44488801909aa1abc35886670cd2196c01193a500ee4944249849104aa03ca00ec03b0d521ac4334865b003a04d4954802900ee0094a2c80cb01cd0066354803b1a4e1abc3498019025204e407c8133058a19fc09d93a9039e180c2cf861b29f607b406e81208033006453f86af007630a43548d270cf61a4c42a884d0f72018c2cf8c2a80331aa401d801910721c7c693867b02c65ec49bd8ad280331aa401d8d270d5e1a4c00c80631792167c5e5403b80760224354802923e500ee027803b0d52135c61040898d62005c60f804f809e2a6c05093690111028635486b1148e5be40db957308b61292044c0090d624aa43578057866648fc028404f8d5200a201dc6b10076013c55c804f0d6219a42b38009155a269c53e805714b602c418f8f7b0047008c9c182f480af013c358866914fa00242b386af0c6e08f49c2945926d24aa4030804d2bea02240ff80f6809f1abc334804f0c6e08f4a2c80570ace0024afa8061013b07fc43e406180f20a1cb2940578236013e01d86af0d521ac40278c0d1a4e340c59e80b5063e1dc4682404f8d62013c64d85030d6200240308a9b00ae159c9c18091a55223f2030c04d0d62015c004856700c2304c6668b43063e02c40488f7480c301342b386b1002e01cc04e810280af00243588a1c809f00ec358804f016a013c02b86af0d521ac400489bb143e288c0e78a2080af1ac44f180e91825013e01d86b119ea0f04354856703ea1abc35486b102de013c60a815f18222bf46098281028d013e050804f1e060c7c0a98b41168a0d94596404f8c1e043c5a18ccd009e344201dc0fd0d5e1aa43588669007629fc55f8abb157a19ec2ff859f0d0e296c9c282f714da2214377403b81fa1abc358865b28e60c2c427876b102203fc01d8d1102622d04b78897304a6018464d81171a1100ee07f80fd28e6213c40886af0d621a4c098803b0b3e186c02b806110a62cb464d80d301062cfa01dc1310a9603f407f86a928e621443a7884d0f0e213c403830b0c1a1b7c35786b10cd2196c6098b430462189cafd92cf102e342c2cb83af007607640518bb0807714b42b5856f0bba1794309834705ea326c01d802902b600248fe814f141904c6296811b8d5205ca07fc0fd0d5251cc42788070ed60c2c29686af0d62196c60a8d131a7e03fc0b98b4481ff5bc496782532bc6326c2cb81d92b2e343207ec6a90d6204fc07e80ff0cfe05a408786af0d62046c0af86a9027e1a4c2cf861b0c0658ec9d494fb0262054a069d3e52f32213caac9770804708f406940018002008a0b8c00104990456000811482df000418b4169800205c20b1c0010be901f6000807c82bf000460b415d800228920a9c001168d052e00089c6829300044f7413f8002346a09dc0011aad04e60008c2c826700045e641298002354a092c001160d048e0008c42824300045ad411f80022db208dc0011a29043e0008d16821700046a0410580020c4207fc001176903f60008ac081f3000456a40f38002142a06dc169144d036645d951e819f000428584e7001503362878a1c819300045184073a6b2151a010d5c30a8d006e000850d00e6144400d8021013b02746ea967f12322a2a04ed48b02bd01d617b81d30a6d008600085110036265c287850d00e628cc507802100ea28ba010c001013a28c200dc00109320324039802120d6430c07e801b1f1214b489180d91f0204ecac340c98002008403988f08177430c00d8f890342471a010c0010a2201cc07d40138d22004a000c001004100ee2a5803a812f189c11a825b05b61b7c60f809710e221d44eb829503de1a9434182fd286e0b040e1875d0f461e8409e82150eee201ca0d826b259e096407f80db09460e34b3b402d95164e0c1cf4013a42e0d5406740018026000401680cd26aa0412057d6fb29f207e46cd403186e600c2048d3830035) (ReplayFast.packedGroup 6 0x19eca34800d109a1ee40608bbe8007042c60f800b1a86009c51680210fe6000c42c977f1a5d009e005852d00260452010c10b1952182c0058d43004a307c69f829b1459004e0048a2d0026307c01280210d62002c014961d27be4edc69b8203254e2d3a012c0190043042c5df8309001228b460f8d430fe61c84006401398da5c0c0068847245231b408583030026307c05489092cd628b2009cc6d183e042c15d8d42801b042c98d94511a5e32a4001c0130042485c9b2822706ba000c2818d75091e13dc27c8b61052601aa001d21726ca089c0f1802b004e00340098021001257d429180032986029c03b812f03aa28b2006c3b5242e4d9411380830c620032009c01301be004c9b29217044e00cc2e38631076a003608581670dd2500400640138042009490b9365044e0d7434883c106aa57e401680330b8e15cc009852123c2475c1b69535132a09ca009c6af0c5e004a019d21726ca089c0d7402da42e4d941138025004206bc281921726ca089c1ae85c7005a04440aa805e805b140c90b9365044e078c013835d002601ac2e88451014d0096a348acb177e042c3068025242e4d9411381e30056086c6259363022600840ec86910d0600b401982c30dea0aba019d4ab0b2e00d42908d3702161a0c306921522ca478442788470af215dc40391ff2a3e00cc68c40358dd2007407888e2805b042c341936300424d942cb802d100621649c3891b006634649668d108067042c0198cf1040a33aa019c831269235ba016c683285500969b1802126ca165c0859401004a31ac5c68c63152631644188683023900969b1811300424d942cb921703b2042c0128bbf0c1a044c90b81d90d060a4431d4025821629cc56c8ab5157a1a0c14882ad25ea20c2010c0010dd20d7434880210d5a553c9b1810704ca13ca010c00108ca485c9b2822706ba1a440108493004a1acc0d785c6804b0d7423286910042124ca4886e926ca4e0403d8157079e01fc14b82570b02016a010c6e908ca485c9b282270d222d8435993cd02ad007e010832e80330064354800b00125aa200cd4270a3a0064012801f13e90096a13851d0d5248dc9738025003e03244e180971489009600f94270a3a1aa491b80c9137a17fc4e8886b13c9007e3549237284e1c4c31a851d003e00b2010c0050665007ea13851d0dce05ea00cd427003212cc28e86a90e2617b4973806d0076051200cc00b25ce509c28e801f09d6587435487130c6a17b42ee80050666008417a86630cea1b4c26783a10031008637382e90149007ea13851d0d521c4c31a85ed25ce4fe4a2d82ed252e19d427586d32f3a133a00cc6d3099e4e442c1965e802f54541994015849640b2006c10500190046191831f14cd003eadb8330800f069c0194005801e00540c78007000a0ca408280111516040c416822c80231ba40c780170bca00441cf82f5116e053401440118dd2005ca6181192b8600a40088dd500860144be28c2e802303cc01c891907ce007a007c105000a00a400a8007000a0ca40c78011047a1ad400781bd21da4404191801909d656340a6816d05e900660c785290046107420a87b12986444c024911b21ba3b3c1c480e3041600d459a925b1f9a04f4080903c801f063c13f82f700320c8c09c8a8116f2307c341860d0c3a003c06c4019a20200dc02295b924e1005e0328238801f17fc17b84eb001e1b6c33c85972f624a1440c401580120bdc00a8a2f0192005c51685ff003221bc0038a49011603242ff8a27065209fc32194e30b2e166450586db148613acb2c9407248601444f84019802a28bc0648017145a17fc194827f0032213c423881123fe206405692cd0b2e287c27586da803303242ff94de802f005451780c90652194c00b85ff0c0a28fa00bc0170652005451786530192289c13f82f700321bcc4278847102247fc131881925125b2c50785972f41006606482f7135e28fc98d89d7183e213c0ee86a10ed620cc2ea9424802f0054517800713e20bdc06483290ca6290c98d884d0f0e213c3b5868104fe26cc4ee80d126720a3c86a82ad02fe094200ac0050d6a00a2008c1c90041001e003923700320002003c0050052002497380050652001c04788b7247e0202003c8e30db61a2411597d50515001619482f7000a54649b49573000e5cdc02781c901da59c2003d2e7247e55cca13951904fe32f44888a27145e03245078007002e472402e8c1e800f28840a38a1e800b0024002800702024aa409a80252696000a003c009000a0ca417b804b00b2307c0a489f1112e278a002c00500c6002401e8a26800b0ca413f800900ae13ac0039197000a13a400a8011007d001602b800700120544002808680af47dc252806100ae218c39a83e100a6041202bc061094a00241428057284601c2030c329094a072414686db001209fc0088845145d001603195b902d64a5c8fb80cf08ca018408684a509960f14207800480c7018c0048a2700662442031c04b01a901862748057811a132a027d65d0392223a018c0c7006100e6026802908de05b2019c093255500be01c81588043008408192c7151500860c781c92b6e03b470e839e80230044072803c802f135c33d93ab1455002e005801709ea13e400a8285004201a4575402180164da400b804d2e62159ca458042802f00840059731002e)) (q (ReplayFast.packedGroup 5 0xa48e4400d801a001c8e3400d809a001c8e44003831e000c01f88f1031e508c00380b68007063c0038037037a43ec00180070dd2003400292b305de02cc0e4866901290036003800d000e063c01b81bd003e04dca498c36801b063c0158eed0172508c0128708800f003400480190046001c6f3819a800f000c0058007001a003c00480db0032010c0de80110c1a00cc9da88510e46008c0158535087a10ec29984d5005209043a7800505ee009c14c801b0d6a00ac00c965b18964ef400b81132846061c0cf8014802f27f401788790286220401080171146092a013c00b000e0034007800901b600640118011037a001417a8243004e032c03c81cd0ee5009e0cd80188047002c0078009000e1ba4174802302ca00a2011c00d0012006401383bb0095006e00c938727320584384400f8016003400782ef0532008c0c78043002200cc18380c3025a4e64592400f801a006c004800e8037006c011c0090031006e003818f13024e6c00f40078036002400c802b12220064003804a8037003402680090036006401180bb077600d2006c00d001208f4018803b005a007c0248041003600aa018c00d001200640188049008200ac384801b00a10106adc8041008a093a024c04d00b100c60068005003e4accadc80eb024d005e4308921072500360068017001600242938331001a005c004800b0a4a00a4004961d009e00c2016d2a928c5005e004800d003208f400f803b009500360048017005600b404f800c805b005c004802b005a001c02a402d802e00240158049005a508c80a40178036002400b802d00ae014202cc04100550036004823d03ce0ccc006876c80830064020804a80af0134004803480ab0024025801880a3002411e800b00560bd4a61804d0a561e5420a812b01c1013e31c86ad000a13ac1248099000e107406b4031801208f4005802b04824acc17a8029003a149400286630cd219d414c8639049209e40ce803109d601bca6180c7083a21dc0f580af02e21e52024c0092986371c016c0090032002c124801d0059011e0c788bd284609a2021c043023e0c7c09140458012570c02696292cfe0064a118a8a80870c941918124807f0134015c02b284600640d894c3116500f600c8525117900e69278332806b006454594c300aa4b12019c18f128a2e0418f8af8805b23041fa402b8da206cc00c402792220062012c109010a5642010c04717410076293801b0a55006600c800b0001006651980c913a2504c42391ff13ca4a240014011802229fa005c0190015004e11d97668017007400580290e29003611480bc8007000c692801319f6009469f8c1f0216) (q (ReplayFast.packedGroup 2 0x530c00392728023059445e4005801a0014001800700220724adc88d4802300440068005001e000c003800b270a0a1c3318669047a063c37495b909e2011ca11924f2a52494447e86d900fe01f405f801d007a014c0a0925480230034002800f0006063c00395b7270a19a4adc84f1249e004a007c00d000e) (ReplayFast.packedGroup 1 0x2400c8001000a0cc40028003031e026c00182e9001a003c0c7800b0dd2004400180050072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30864 : (runProg 6 (evenMask 217) (s30864,get4 s30864 0) p30864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  intro h14 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R (R Z7141 u46 46) u95 95),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),(R (R Z4994 u45 45) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1998 u47 47),(R Z5453 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2756 53),(R Z6326 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4134 u86 86),(R Z7302 u80 80),(R u68 Z173 68)⟩,⟨Z1186,(R (R Z5095 u86 86) u91 91),Z1186,Z1186⟩,⟨(R u106 Z2177 106),Z5575,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z6734,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u65 Z415 65)⟩,⟨Z1509,(R Z5215 u91 91),Z1509,Z1509⟩,⟨Z2293,(R (R Z5795 u45 45) u109 109),Z2293,Z2293⟩,⟨(R Z3208 u128 128),(R Z6854 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),Z4682,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u14 Z664 14)⟩,⟨Z1816,(R (R Z5326 u90 90) u91 91),Z1816,Z1816⟩,⟨Z2645,Z5966,Z2645,Z2645⟩,⟨Z3550,(R (R Z7021 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7179 u95 95),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z5025 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2024,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2024,Z2024⟩,⟨(R u53 Z2810 53),Z6470,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4193 u91 91),(R (R Z7352 u64 64) u128 128),(R u14 Z248 14)⟩,⟨Z1302,(R Z5131 u86 86),Z1302,Z1302⟩,⟨Z2198,Z5679,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z6761 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z512,Z4529,(R (R Z7484 u46 46) u80 80),Z512⟩,⟨Z1571,Z5251,Z1571,Z1571⟩,⟨(R Z2448 u109 109),(R (R Z5817 u45 45) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3335,Z6894,Z3335,Z3335⟩⟩,⟨⟨Z719,(R (R Z4906 u86 86) u91 91),(R Z7755 u46 46),Z719⟩,⟨(R u68 Z1854 68),(R Z5362 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,Z6030,Z2672,Z2672⟩,⟨Z3593,(R Z7053 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3863,Z7220,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5044,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2053,(R Z5506 u91 91),Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z316,(R Z4258 u90 90),(R Z7393 u46 46),Z316⟩,⟨Z1367,(R Z5163 u86 86),Z1367,Z1367⟩,⟨Z2232,Z5699,Z2232,Z2232⟩,⟨(R Z3074 u64 64),(R Z6782 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4626 u45 45) u109 109),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),Z5280,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z5833 u45 45) u109 109) u120 120),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3422,Z6927,Z3422,Z3422⟩⟩,⟨⟨Z767,Z4932,(R (R Z7788 u47 47) u95 95),Z767⟩,⟨Z1924,(R (R (R Z5394 u45 45) u90 90) u109 109),Z1924,Z1924⟩,⟨(R Z2714 u120 120),Z6142,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3647,(R (R Z7073 u80 80) u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3886,Z7273,(R u4 Z151 4)⟩,⟨Z1134,(R Z5068 u86 86),Z1134,Z1134⟩,⟨(R u57 Z2097 57),Z5552,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4328 u91 91),(R Z7428 u80 80),(R u4 Z346 4)⟩,⟨Z1470,(R (R Z5189 u86 86) u120 120),Z1470,Z1470⟩,⟨(R Z2266 u42 42),Z5733,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6820 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4646 u45 45) u109 109),(R (R Z7626 u64 64) u128 128),(R u14 Z607 14)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨Z2585,Z5856,Z2585,Z2585⟩,⟨Z3503,Z6969,Z3503,Z3503⟩⟩,⟨⟨Z888,(R Z4954 u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),Z888⟩,⟨Z1964,(R Z5420 u91 91),Z1964,Z1964⟩,⟨(R u117 Z2739 117),(R Z6234 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3722,(R (R Z7106 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R (R Z7157 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4999,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),(R Z5461 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2760 53),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4157 u45 45) u86 86) u109 109),Z7310,(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),(R (R Z5101 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2181 106),Z5584,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2974 121),Z6738,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4482 u45 45) u109 109),(R (R Z7465 u47 47) u80 80),(R u65 Z424 65)⟩,⟨(R u14 Z1519 14),(R Z5221 u91 91),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u106 Z2391 106),Z5802,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3233 u64 64),(R Z6870 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4692,(R Z7699 u95 95),(R (R u14 Z676 14) u46 46)⟩,⟨(R u4 Z1825 4),(R Z5333 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z5978,Z2649,Z2649⟩,⟨Z3568,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R (R Z7187 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5030 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2028,(R Z5489 u91 91),Z2028,Z2028⟩,⟨(R u53 Z2820 53),Z6506,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4206,(R (R Z7361 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1311,(R Z5136 u86 86),Z1311,Z1311⟩,⟨Z2216,(R (R (R Z5683 u45 45) u109 109) u120 120),Z2216,Z2216⟩,⟨(R u121 Z3026 121),Z6766,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z518,Z4551,Z7491,Z518⟩,⟨(R u96 Z1643 96),Z5256,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2452,(R (R Z5821 u45 45) u109 109),Z2452,Z2452⟩,⟨Z3351,(R (R Z6900 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z744,(R (R (R Z4913 u45 45) u86 86) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),Z744⟩,⟨(R u68 Z1862 68),(R Z5372 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,Z6077,Z2678,Z2678⟩,⟨Z3603,Z7058,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,(R (R Z7237 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5050,Z1087,Z1087⟩,⟨Z2060,Z5525,Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6642 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z327,(R (R (R Z4281 u45 45) u90 90) u109 109),(R Z7399 u80 80),Z327⟩,⟨Z1404,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1404,Z1404⟩,⟨Z2236,Z5707,Z2236,Z2236⟩,⟨Z3088,(R Z6788 u80 80),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4633 u45 45) u109 109) u120 120),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1734 u42 42),(R (R Z5285 u45 45) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5837 u45 45) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,(R Z6934 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4936,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),(R Z5398 u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2718 u120 120),(R Z6158 u47 47),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3675,(R (R Z7078 u46 46) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4089 u45 45) u109 109),(R (R Z7286 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1151,(R (R Z5076 u86 86) u90 90),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5560 u45 45) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),(R Z6702 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4342 u91 91),(R (R Z7441 u47 47) u80 80),(R u4 Z353 4)⟩,⟨Z1479,(R Z5196 u90 90),Z1479,Z1479⟩,⟨(R u106 Z2270 106),Z5740,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6830 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4650,Z7633,(R (R Z647 u78 78) u109 109)⟩,⟨Z1787,(R Z5308 u120 120),Z1787,Z1787⟩,⟨Z2607,Z5861,Z2607,Z2607⟩,⟨Z3530,(R (R Z6981 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4960 u91 91),(R (R Z7837 u46 46) u47 47),(R (R Z915 u86 86) u90 90)⟩,⟨Z1968,(R Z5425 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2743 117),Z6256,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3732,Z7122,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R (R Z7162 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5005,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,(R Z5476 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6394,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4162 u86 86),(R (R Z7319 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R Z5108 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2185 106),Z5658,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6744 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R (R Z7471 u47 47) u80 80),(R u65 Z431 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5227 u45 45) u109 109),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2434,(R Z5807 u120 120),Z2434,Z2434⟩,⟨(R Z3258 u128 128),(R (R Z6878 u46 46) u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z706,Z4698,(R (R Z7726 u64 64) u128 128),Z706⟩,⟨(R u4 Z1833 4),(R Z5339 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,(R Z5994 u95 95),Z2662,Z2662⟩,⟨Z3577,(R Z7038 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R Z7192 u80 80),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R Z5034 u45 45) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,(R Z5494 u91 91),Z2033,Z2033⟩,⟨(R u117 Z2844 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z301,(R (R Z4222 u45 45) u109 109),(R (R Z7367 u47 47) u95 95),Z301⟩,⟨Z1343,(R Z5141 u86 86),Z1343,Z1343⟩,⟨Z2221,Z5687,Z2221,Z2221⟩,⟨(R u121 Z3037 121),(R Z6770 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4606 u120 120),Z7510,(R Z543 u91 91)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z5261,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5825 u45 45) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R Z6908 u95 95),Z3357,Z3357⟩⟩,⟨⟨(R Z753 u80 80),(R Z4918 u86 86),(R Z7770 u95 95),(R Z753 u80 80)⟩,⟨(R u53 Z1874 53),(R (R Z5386 u90 90) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,(R (R Z6100 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3620,(R Z7065 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R Z7248 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z5055,Z1097,Z1097⟩,⟨Z2071,Z5530,Z2071,Z2071⟩,⟨(R u57 Z2921 57),(R Z6661 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z332,(R Z4290 u90 90),(R (R Z7408 u47 47) u80 80),Z332⟩,⟨(R Z1419 u32 32),(R (R (R Z5171 u45 45) u86 86) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2240,(R (R Z5725 u45 45) u109 109),Z2240,Z2240⟩,⟨Z3098,Z6795,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4637 u45 45) u109 109),(R Z7584 u46 46),(R u68 Z581 68)⟩,⟨(R u106 Z1740 106),(R (R Z5289 u45 45) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5843 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z6941 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4944 u45 45) u90 90) u109 109),Z7806,(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),(R Z5405 u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),Z6170,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z7085,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4105 u120 120),(R (R Z7292 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1162,(R (R Z5081 u86 86) u90 90),Z1162,Z1162⟩,⟨(R u106 Z2164 106),(R (R Z5564 u45 45) u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2942 121),(R Z6716 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4362 u91 91),(R (R Z7449 u46 46) u80 80),(R u68 Z372 68)⟩,⟨(R Z1497 u95 95),(R Z5201 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2276,(R Z5749 u120 120),Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4668,(R Z7654 u95 95),(R Z651 u109 109)⟩,⟨Z1796,(R (R Z5315 u90 90) u91 91),Z1796,Z1796⟩,⟨Z2611,Z5866,Z2611,Z2611⟩,⟨Z3536,(R (R Z7000 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z938,(R Z4965 u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),Z938⟩,⟨Z1972,(R Z5445 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6274,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,(R Z7128 u95 95),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5009,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2018,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2018,Z2018⟩,⟨Z2806,Z6426,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4174 u86 86) u120 120),(R (R Z7342 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5114 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z6749 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4510,(R Z7477 u80 80),(R Z464 u42 42)⟩,⟨Z1567,Z5234,Z1567,Z1567⟩,⟨Z2444,(R Z5813 u120 120),Z2444,Z2444⟩,⟨(R Z3263 u95 95),(R (R Z6883 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z711,Z4722,(R (R Z7732 u64 64) u128 128),Z711⟩,⟨(R u4 Z1838 4),(R Z5357 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2667,(R Z6014 u46 46),Z2667,Z2667⟩,⟨Z3585,Z7047,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R (R Z7199 u47 47) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),Z5040,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2046,(R Z5498 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2848 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z306,Z4242,(R Z7384 u46 46),Z306⟩,⟨Z1358,(R Z5158 u86 86),Z1358,Z1358⟩,⟨Z2225,(R Z5694 u120 120),Z2225,Z2225⟩,⟨Z3066,(R (R Z6778 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4621 u45 45) u109 109),(R Z7518 u46 46),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),Z5267,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R (R Z5829 u45 45) u109 109),Z2481,Z2481⟩,⟨Z3385,(R (R Z6916 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z759 14),Z4926,(R (R Z7783 u46 46) u95 95),(R u14 Z759 14)⟩,⟨(R u117 Z1907 117),(R (R (R Z5390 u45 45) u90 90) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,(R Z6110 u80 80),Z2700,Z2700⟩,⟨Z3641,(R Z7069 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R (R Z7261 u46 46) u95 95),(R u4 Z147 4)⟩,⟨Z1102,(R Z5062 u86 86),Z1102,Z1102⟩,⟨(R Z2080 u120 120),(R Z5538 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4303 u90 90),(R Z7416 u80 80),(R u4 Z339 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5183 u86 86) u120 120),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2249,(R (R Z5729 u45 45) u109 109),Z2249,Z2249⟩,⟨Z3102,Z6800,Z3102,Z3102⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4642 u45 45) u109 109),(R (R Z7602 u47 47) u95 95),(R Z595 u80 80)⟩,⟨(R u106 Z1749 106),(R Z5294 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,(R Z5849 u120 120),Z2560,Z2560⟩,⟨Z3472,Z6953,Z3472,Z3472⟩⟩,⟨⟨Z864,(R Z4949 u90 90),(R (R Z7817 u64 64) u128 128),Z864⟩,⟨Z1954,(R (R Z5413 u90 90) u120 120),Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6210,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z7093,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4125 u86 86) u90 90),(R Z7296 u80 80),(R u68 Z169 68)⟩,⟨(R Z1179 u95 95),(R (R Z5090 u86 86) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2173 106),Z5570,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,Z6726,Z2946,Z2946⟩⟩,⟨⟨Z387,Z4398,(R (R Z7456 u80 80) u95 95),Z387⟩,⟨Z1505,(R Z5207 u90 90),Z1505,Z1505⟩,⟨(R u106 Z2281 106),(R (R Z5791 u45 45) u109 109),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3204,(R (R Z6847 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z657 14),Z4676,(R (R Z7666 u64 64) u128 128),(R u14 Z657 14)⟩,⟨Z1808,(R (R Z5320 u90 90) u91 91),Z1808,Z1808⟩,⟨Z2633,(R Z5871 u120 120),Z2633,Z2633⟩,⟨Z3543,(R Z7007 u95 95),Z3543,Z3543⟩⟩,⟨⟨Z956,Z4973,(R (R (R Z7851 u46 46) u64 64) u128 128),Z956⟩,⟨Z1976,(R Z5449 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2752 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,(R (R Z7136 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R Z7143 u95 95),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z4995,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2000,(R Z5455 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2757 53),(R Z6330 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4141 u86 86),(R (R Z7303 u46 46) u80 80),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R (R Z5097 u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2178 106),Z5576,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),Z6735,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4415,(R Z7462 u80 80),(R u65 Z418 65)⟩,⟨(R u14 Z1510 14),(R Z5216 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u106 Z2385 106),Z5797,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3209,(R (R (R Z6855 u64 64) u95 95) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z666 14),Z4683,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u14 Z666 14)⟩,⟨Z1817,(R Z5328 u90 90),Z1817,Z1817⟩,⟨Z2646,Z5968,Z2646,Z2646⟩,⟨Z3563,(R Z7024 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,Z7182,(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5026,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2025,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2025,Z2025⟩,⟨(R u53 Z2817 53),Z6471,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z251,(R Z4195 u91 91),(R Z7353 u95 95),Z251⟩,⟨Z1305,(R Z5133 u86 86),Z1305,Z1305⟩,⟨Z2204,(R (R Z5680 u45 45) u109 109),Z2204,Z2204⟩,⟨(R u57 Z3013 57),Z6762,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z514,Z4534,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z514⟩,⟨Z1572,Z5252,Z1572,Z1572⟩,⟨(R Z2449 u109 109),(R (R Z5818 u45 45) u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4907 u86 86),(R (R Z7758 u64 64) u128 128),Z722⟩,⟨(R u68 Z1857 68),(R (R (R Z5365 u45 45) u90 90) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z6038,Z2673,Z2673⟩,⟨Z3594,Z7055,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,Z7221,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5046,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2055,(R Z5508 u91 91),Z2055,Z2055⟩,⟨(R Z2881 u64 64),(R (R Z6626 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z321,(R Z4265 u90 90),(R (R (R Z7394 u46 46) u64 64) u128 128),Z321⟩,⟨Z1394,(R Z5164 u86 86),Z1394,Z1394⟩,⟨Z2233,Z5700,Z2233,Z2233⟩,⟨(R Z3075 u64 64),(R Z6783 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4628 u45 45) u109 109),(R (R Z7556 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R Z5281 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z5834 u45 45) u109 109) u120 120),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3424,(R Z6929 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z773 14),(R Z4933 u120 120),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u14 Z773 14)⟩,⟨Z1931,(R (R (R Z5395 u45 45) u90 90) u109 109),Z1931,Z1931⟩,⟨(R Z2715 u120 120),Z6146,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3651,(R Z7075 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4057 u90 90),(R (R Z7277 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1135,(R (R Z5069 u86 86) u120 120),Z1135,Z1135⟩,⟨(R u57 Z2099 57),(R Z5555 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4333 u91 91),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z347 4)⟩,⟨Z1471,(R Z5192 u86 86),Z1471,Z1471⟩,⟨Z2267,(R Z5734 u120 120),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6823,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4647 u45 45) u109 109),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z625 u45 45)⟩,⟨Z1771,(R Z5303 u120 120),Z1771,Z1771⟩,⟨Z2598,(R Z5858 u120 120),Z2598,Z2598⟩,⟨Z3505,(R (R Z6970 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4957 u91 91),(R (R Z7832 u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1965,(R Z5422 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R Z6236 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,Z7112,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R Z7159 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z5001,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2005,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2761 53),Z6350,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7311 u95 95),(R u65 Z202 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5103 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2182 106),Z5654,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6739 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4483 u45 45) u109 109),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u65 Z427 65)⟩,⟨(R u14 Z1520 14),Z5223,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5803 u120 120),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6872,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4694 u120 120),(R (R Z7702 u47 47) u95 95),(R (R u14 Z677 14) u46 46)⟩,⟨(R u4 Z1827 4),(R Z5334 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z5986,Z2659,Z2659⟩,⟨Z3570,(R Z7034 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7188 u80 80),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z5031 u45 45) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2029,(R (R Z5490 u91 91) u120 120),Z2029,Z2029⟩,⟨(R u53 Z2821 53),Z6510,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4217,(R Z7362 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1312,(R Z5137 u86 86),Z1312,Z1312⟩,⟨Z2217,(R (R Z5684 u45 45) u109 109),Z2217,Z2217⟩,⟨(R u121 Z3027 121),Z6767,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z532,(R (R Z4590 u45 45) u109 109),(R (R Z7500 u64 64) u128 128),Z532⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5257,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R Z2453 u109 109),(R (R Z5822 u45 45) u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨Z746,(R Z4914 u86 86),(R Z7766 u47 47),Z746⟩,⟨(R u68 Z1863 68),(R (R (R Z5382 u45 45) u90 90) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2679,Z6078,Z2679,Z2679⟩,⟨Z3609,(R Z7059 u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,Z7242,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5052 u120 120),Z1088,Z1088⟩,⟨Z2061,Z5526,Z2061,Z2061⟩,⟨(R u57 Z2917 57),Z6646,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z328,(R (R (R Z4282 u45 45) u90 90) u109 109),(R Z7400 u80 80),Z328⟩,⟨Z1409,(R (R (R (R Z5168 u45 45) u86 86) u109 109) u120 120),Z1409,Z1409⟩,⟨Z2237,(R (R Z5717 u45 45) u109 109),Z2237,Z2237⟩,⟨Z3092,(R (R Z6789 u46 46) u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4634 u45 45) u109 109) u120 120),(R (R Z7566 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1735,(R (R Z5286 u45 45) u109 109),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5838,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,(R Z6936 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4937 u90 90) u91 91),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z840 65)⟩,⟨(R Z1946 u46 46),(R (R Z5399 u90 90) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2721 53),Z6162,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R (R Z7079 u47 47) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4090 u45 45) u109 109),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1155,(R (R Z5077 u86 86) u90 90),Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R (R Z5561 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4344 u91 91),(R Z7442 u80 80),(R u68 Z361 68)⟩,⟨Z1481,(R Z5197 u90 90),Z1481,Z1481⟩,⟨(R u106 Z2271 106),(R Z5743 u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3158,Z6831,Z3158,Z3158⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4657 u120 120),Z7635,(R (R Z648 u78 78) u109 109)⟩,⟨Z1788,(R Z5309 u120 120),Z1788,Z1788⟩,⟨Z2608,Z5862,Z2608,Z2608⟩,⟨Z3531,Z6990,Z3531,Z3531⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z4961 u91 91),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨Z1969,(R (R Z5427 u91 91) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2744 117),(R Z6260 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,Z7123,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R (R Z7166 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z5006,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2011,(R (R Z5477 u91 91) u120 120),Z2011,Z2011⟩,⟨(R u117 Z2785 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4165 u86 86),Z7321,(R u65 Z212 65)⟩,⟨(R u57 Z1245 57),(R (R Z5111 u86 86) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2186 106),(R Z5659 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,(R Z6745 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z440,(R Z4498 u120 120),(R (R (R Z7473 u64 64) u80 80) u128 128),Z440⟩,⟨Z1564,Z5228,Z1564,Z1564⟩,⟨Z2435,Z5808,Z2435,Z2435⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6879 u46 46),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z707,Z4699,(R Z7728 u46 46),Z707⟩,⟨(R u4 Z1834 4),(R Z5352 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z6002,Z2663,Z2663⟩,⟨Z3579,Z7042,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R (R Z7193 u80 80) u95 95),Z35⟩,⟨(R u53 Z1032 53),(R (R Z5035 u45 45) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,(R (R Z5495 u91 91) u120 120),Z2038,Z2038⟩,⟨(R u117 Z2845 117),Z6548,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,Z4229,(R Z7368 u95 95),Z302⟩,⟨Z1346,(R Z5143 u86 86),Z1346,Z1346⟩,⟨Z2222,(R Z5689 u120 120),Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z6773,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4608 u120 120),(R (R Z7511 u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z5262,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5826 u45 45) u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,Z6910,Z3359,Z3359⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4920 u86 86),(R (R (R Z7775 u64 64) u95 95) u128 128),(R (R Z754 u80 80) u95 95)⟩,⟨(R u53 Z1887 53),(R Z5387 u90 90),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2689,Z6102,Z2689,Z2689⟩,⟨Z3632,Z7066,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R (R Z7256 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5058 u86 86) u91 91),Z1098,Z1098⟩,⟨(R Z2077 u120 120),Z5531,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2922 57),(R Z6662 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z333,(R Z4291 u90 90),(R Z7409 u80 80),Z333⟩,⟨(R Z1420 u32 32),(R (R Z5174 u86 86) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2241,(R (R Z5726 u45 45) u109 109),Z2241,Z2241⟩,⟨(R Z3099 u128 128),Z6796,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4638 u45 45) u109 109),(R (R Z7587 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u106 Z1743 106),(R (R Z5290 u45 45) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5845,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3462,(R (R Z6943 u47 47) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z851 65),(R Z4945 u90 90),(R (R Z7807 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),(R Z5407 u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,(R Z7086 u95 95),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4106 u120 120),(R Z7293 u80 80),(R u68 Z166 68)⟩,⟨Z1165,(R (R (R Z5084 u86 86) u90 90) u120 120),Z1165,Z1165⟩,⟨(R u106 Z2166 106),(R (R Z5565 u45 45) u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2943 121),Z6719,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4389 u45 45) u109 109),(R (R Z7450 u47 47) u80 80),(R u68 Z373 68)⟩,⟨Z1498,(R Z5202 u90 90),Z1498,Z1498⟩,⟨Z2278,Z5751,Z2278,Z2278⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6839 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z653 14),Z4670,(R (R Z7657 u47 47) u95 95),(R u14 Z653 14)⟩,⟨Z1802,(R (R Z5316 u90 90) u91 91),Z1802,Z1802⟩,⟨Z2613,Z5867,Z2613,Z2613⟩,⟨Z3538,(R Z7004 u95 95),Z3538,Z3538⟩⟩,⟨⟨Z940,Z4970,(R (R (R Z7847 u47 47) u64 64) u128 128),Z940⟩,⟨Z1973,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1973,Z1973⟩,⟨(R u117 Z2749 117),(R Z6278 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R Z7133 u46 46),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R (R Z7172 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5010,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2020,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2020,Z2020⟩,⟨(R u53 Z2807 53),Z6442,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4178 u86 86),(R Z7344 u95 95),(R u65 Z219 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5127 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2191,(R (R Z5672 u45 45) u109 109),Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z6754,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4521 u45 45) u109 109),(R (R (R Z7478 u64 64) u80 80) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨Z1568,Z5247,Z1568,Z1568⟩,⟨Z2445,Z5814,Z2445,Z2445⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩,⟨⟨Z713,Z4730,(R (R (R Z7740 u64 64) u95 95) u128 128),Z713⟩,⟨(R u68 Z1848 68),(R Z5358 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R Z6018 u47 47),Z2668,Z2668⟩,⟨Z3586,Z7048,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R Z7200 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5041,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,(R Z5500 u91 91),Z2047,Z2047⟩,⟨(R Z2857 u120 120),(R Z6577 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z309,Z4246,(R (R Z7387 u64 64) u128 128),Z309⟩,⟨Z1363,(R Z5160 u86 86),Z1363,Z1363⟩,⟨Z2226,Z5695,Z2226,Z2226⟩,⟨Z3068,(R Z6779 u80 80),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4622 u45 45) u109 109),(R Z7522 u95 95),(R u4 Z551 4)⟩,⟨(R u1 Z1668 1),(R (R Z5277 u45 45) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,(R (R Z5830 u45 45) u109 109),Z2482,Z2482⟩,⟨Z3386,Z6919,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z760 14),Z4928,(R (R Z7784 u47 47) u95 95),(R u14 Z760 14)⟩,⟨(R u117 Z1909 117),(R (R (R Z5391 u45 45) u90 90) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2706,Z6122,Z2706,Z2706⟩,⟨Z3642,(R Z7070 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3883,(R (R Z7262 u47 47) u95 95),(R u4 Z148 4)⟩,⟨Z1129,(R Z5064 u86 86),Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z5539,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2930 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4306 u90 90),(R (R Z7420 u47 47) u80 80),(R u4 Z340 4)⟩,⟨Z1447,(R Z5184 u86 86),Z1447,Z1447⟩,⟨Z2252,(R (R Z5730 u45 45) u109 109),Z2252,Z2252⟩,⟨(R Z3103 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4643 u45 45) u109 109),(R (R (R Z7604 u64 64) u95 95) u128 128),Z599⟩,⟨(R u106 Z1752 106),Z5296,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,Z5852,Z2576,Z2576⟩,⟨Z3489,Z6957,Z3489,Z3489⟩⟩,⟨⟨Z873,(R Z4950 u90 90),(R (R Z7822 u64 64) u128 128),Z873⟩,⟨Z1959,(R (R Z5414 u90 90) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2736 53),(R Z6222 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R (R Z7094 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4126 u86 86) u90 90),(R Z7297 u80 80),(R u68 Z170 68)⟩,⟨(R Z1180 u95 95),(R (R Z5091 u86 86) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2174 106),Z5571,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2947 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,(R (R (R Z7457 u46 46) u80 80) u95 95),(R u1 Z389 1)⟩,⟨(R u14 Z1506 14),(R Z5210 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u106 Z2282 106),(R (R (R Z5792 u45 45) u109 109) u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3205 u128 128),(R Z6849 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4678 u120 120),(R (R Z7672 u64 64) u128 128),(R u14 Z658 14)⟩,⟨Z1813,(R (R Z5321 u90 90) u91 91),Z1813,Z1813⟩,⟨Z2634,Z5954,Z2634,Z2634⟩,⟨Z3545,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R Z964 u91 91),(R Z4975 u120 120),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1977,(R (R Z5450 u91 91) u120 120),Z1977,Z1977⟩,⟨Z2753,(R Z6306 u80 80),Z2753,Z2753⟩,⟨Z3778,(R Z7138 u95 95),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u1 Z7 1)⟩,⟨Z970,Z4997,Z970,Z970⟩,⟨(R Z2001 u47 47),(R (R (R Z5456 u45 45) u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2758 53),(R (R Z6334 u46 46) u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,(R Z4142 u86 86),(R (R Z7304 u47 47) u80 80),Z175⟩,⟨(R Z1207 u32 32),(R (R (R Z5098 u86 86) u91 91) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2179 106),(R Z5582 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),Z6736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4417,(R Z7463 u80 80),(R u65 Z421 65)⟩,⟨(R u14 Z1517 14),(R (R Z5218 u91 91) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u106 Z2386 106),(R Z5798 u120 120),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3211,(R (R Z6862 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z669 14),Z4686,(R (R Z7687 u64 64) u128 128),(R u14 Z669 14)⟩,⟨Z1818,(R Z5331 u90 90),Z1818,Z1818⟩,⟨Z2647,(R Z5970 u80 80),Z2647,Z2647⟩,⟨Z3564,(R (R Z7026 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7185 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z5027,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2026,(R (R (R Z5487 u45 45) u91 91) u109 109),Z2026,Z2026⟩,⟨(R u53 Z2818 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z258,Z4197,(R Z7358 u46 46),Z258⟩,⟨Z1308,(R (R Z5134 u86 86) u120 120),Z1308,Z1308⟩,⟨(R Z2212 u47 47),(R (R Z5681 u45 45) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z515,(R Z4538 u120 120),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),Z515⟩,⟨Z1573,(R Z5254 u120 120),Z1573,Z1573⟩,⟨(R Z2450 u109 109),(R (R (R Z5819 u45 45) u109 109) u120 120),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3339,Z6896,Z3339,Z3339⟩⟩,⟨⟨(R Z729 u47 47),(R Z4910 u86 86),(R (R Z7762 u64 64) u128 128),(R Z729 u47 47)⟩,⟨(R u68 Z1859 68),(R Z5366 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2675,Z6040,Z2675,Z2675⟩,⟨Z3595,Z7056,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R Z7223 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5047 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2056,Z5521,Z2056,Z2056⟩,⟨Z2882,(R (R Z6628 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z322,(R Z4269 u90 90),(R (R (R Z7396 u47 47) u64 64) u128 128),Z322⟩,⟨Z1398,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1398,Z1398⟩,⟨Z2234,(R Z5703 u120 120),Z2234,Z2234⟩,⟨Z3086,(R (R Z6784 u80 80) u95 95),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4629 u45 45) u109 109),(R Z7562 u46 46),(R u4 Z561 4)⟩,⟨Z1706,Z5282,Z1706,Z1706⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5835 u45 45) u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3425,(R (R Z6931 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),Z4934,(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z783 u32 32)⟩,⟨Z1937,(R (R (R Z5396 u45 45) u90 90) u109 109),Z1937,Z1937⟩,⟨Z2716,Z6150,Z2716,Z2716⟩,⟨Z3671,(R Z7076 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4085,Z7278,(R u4 Z158 4)⟩,⟨Z1137,(R Z5070 u86 86),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5556,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2936 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4337 u45 45) u91 91) u109 109),(R (R Z7435 u80 80) u95 95),(R u4 Z351 4)⟩,⟨Z1472,(R (R Z5193 u90 90) u91 91),Z1472,Z1472⟩,⟨(R Z2268 u42 42),Z5737,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6827,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z637,(R (R Z4648 u45 45) u109 109),(R (R (R Z7631 u47 47) u64 64) u128 128),Z637⟩,⟨Z1773,Z5305,Z1773,Z1773⟩,⟨Z2601,(R Z5859 u120 120),Z2601,Z2601⟩,⟨Z3527,Z6976,Z3527,Z3527⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4958 u45 45) u91 91) u109 109),Z7835,(R Z913 u86 86)⟩,⟨Z1966,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6250,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,(R (R Z7117 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R Z7160 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z5003,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2008,(R Z5474 u91 91),Z2008,Z2008⟩,⟨(R u53 Z2762 53),Z6358,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4159 u45 45) u86 86) u109 109),(R Z7316 u46 46),(R u65 Z206 65)⟩,⟨Z1235,(R Z5104 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2183 106),(R (R Z5655 u45 45) u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2977 121),Z6740,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4489,(R Z7468 u80 80),(R u65 Z428 65)⟩,⟨(R Z1522 u32 32),Z5224,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2432,Z5804,Z2432,Z2432⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4696 u120 120),(R (R (R Z7704 u64 64) u95 95) u128 128),(R (R u14 Z678 14) u46 46)⟩,⟨(R u4 Z1828 4),(R (R Z5336 u90 90) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z5990,Z2660,Z2660⟩,⟨Z3574,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7190 u80 80),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5032 u45 45) u109 109) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z5492 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6514,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4219,(R Z7365 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨Z1313,(R Z5139 u86 86),Z1313,Z1313⟩,⟨Z2219,(R (R Z5685 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z6768,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4600,Z7501,(R Z540 u91 91)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5259,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2454,(R (R Z5823 u45 45) u109 109),Z2454,Z2454⟩,⟨Z3353,(R Z6902 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z749,(R Z4916 u86 86),(R (R (R Z7767 u47 47) u64 64) u128 128),Z749⟩,⟨(R u68 Z1864 68),(R Z5383 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2681,Z6082,Z2681,Z2681⟩,⟨Z3611,Z7062,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R Z7244 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5053 u120 120),Z1090,Z1090⟩,⟨Z2065,(R Z5528 u120 120),Z2065,Z2065⟩,⟨(R u57 Z2918 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z329,(R Z4285 u90 90),(R Z7401 u80 80),Z329⟩,⟨Z1410,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1410,Z1410⟩,⟨Z2238,(R Z5721 u120 120),Z2238,Z2238⟩,⟨Z3093,(R (R Z6790 u47 47) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4635 u45 45) u109 109) u120 120),(R (R Z7577 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1736 u42 42),(R (R Z5287 u45 45) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5839 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3441,(R (R Z6937 u80 80) u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R Z4938 u90 90),(R (R Z7802 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1947,(R Z5401 u90 90),Z1947,Z1947⟩,⟨(R u53 Z2724 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3682,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4092 u45 45) u109 109),(R Z7290 u47 47),(R u68 Z163 68)⟩,⟨Z1158,(R (R Z5079 u86 86) u90 90),Z1158,Z1158⟩,⟨(R u121 Z2125 121),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 Z366 68)⟩,⟨(R Z1495 u95 95),(R Z5199 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2272 106),Z5744,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6833,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4658 u120 120),Z7650,(R (R Z649 u78 78) u109 109)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨Z2609,(R Z5864 u120 120),Z2609,Z2609⟩,⟨Z3533,(R (R Z6991 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z917,(R Z4963 u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),Z917⟩,⟨Z1970,(R Z5430 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2745 117),Z6266,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,Z7126,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R (R Z7167 u46 46) u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5007,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2012,(R Z5478 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2787 117),Z6422,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4166 u86 86),(R Z7323 u95 95),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5112 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2187 106),Z5660,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3000 57),Z6746,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4502,(R Z7474 u80 80),(R u14 Z446 14)⟩,⟨Z1565,Z5229,Z1565,Z1565⟩,⟨Z2436,Z5809,Z2436,Z2436⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z708,(R Z4714 u120 120),(R (R (R Z7729 u46 46) u64 64) u128 128),Z708⟩,⟨(R u4 Z1836 4),(R (R (R Z5355 u45 45) u90 90) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6006,Z2665,Z2665⟩,⟨Z3581,Z7043,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R Z7196 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z5036,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,(R Z5496 u91 91),Z2040,Z2040⟩,⟨(R u117 Z2846 117),Z6552,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z303,Z4234,(R (R (R Z7369 u64 64) u95 95) u128 128),Z303⟩,⟨Z1347,(R (R Z5144 u86 86) u120 120),Z1347,Z1347⟩,⟨Z2223,Z5692,Z2223,Z2223⟩,⟨Z3052,(R Z6775 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R Z545 u91 91),Z4612,Z7512,(R Z545 u91 91)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5263,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5827 u45 45) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3373,Z6911,Z3373,Z3373⟩⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R Z4921 u90 90),(R Z7777 u95 95),(R (R Z755 u80 80) u95 95)⟩,⟨(R u117 Z1900 117),(R Z5388 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,Z6106,Z2690,Z2690⟩,⟨Z3633,(R (R Z7067 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,(R Z7259 u95 95),(R u4 Z145 4)⟩,⟨Z1100,(R Z5059 u86 86),Z1100,Z1100⟩,⟨Z2078,(R (R Z5534 u45 45) u109 109),Z2078,Z2078⟩,⟨(R u57 Z2927 57),Z6666,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z334,(R (R Z4297 u90 90) u120 120),(R (R (R Z7410 u64 64) u80 80) u128 128),Z334⟩,⟨(R u96 Z1438 96),(R Z5176 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,(R (R Z5727 u45 45) u109 109),Z2242,Z2242⟩,⟨(R Z3100 u128 128),(R Z6797 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4639 u45 45) u109 109),(R (R Z7596 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1744,(R (R Z5291 u45 45) u109 109),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5846,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R Z6944 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R Z4947 u90 90),Z7810,(R u65 Z854 65)⟩,⟨Z1951,(R (R Z5408 u90 90) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z6190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,Z7087,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4107 u120 120),(R Z7294 u80 80),(R u68 Z167 68)⟩,⟨(R Z1176 u95 95),(R (R Z5087 u86 86) u90 90),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2167 106),Z5566,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2944 121),(R Z6722 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4390 u45 45) u109 109),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u68 Z379 68)⟩,⟨(R Z1499 u95 95),(R (R Z5204 u90 90) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2279 106),(R (R Z5789 u45 45) u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3183 u46 46),(R Z6844 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u14 Z654 14),Z4672,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u14 Z654 14)⟩,⟨Z1803,(R (R Z5318 u90 90) u91 91),Z1803,Z1803⟩,⟨Z2623,Z5868,Z2623,Z2623⟩,⟨Z3539,(R (R Z7005 u46 46) u95 95),Z3539,Z3539⟩⟩,⟨⟨Z941,(R (R Z4971 u45 45) u109 109),(R (R Z7848 u64 64) u128 128),Z941⟩,⟨Z1974,(R Z5447 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z6286,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3763,(R Z7134 u47 47),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7173 u80 80),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5021 u45 45) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2021,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2021,Z2021⟩,⟨(R u53 Z2808 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4182 u86 86),(R Z7350 u47 47),(R u14 Z237 14)⟩,⟨Z1299,(R Z5129 u86 86),Z1299,Z1299⟩,⟨Z2193,(R Z5676 u120 120),Z2193,Z2193⟩,⟨(R u57 Z3010 57),(R Z6755 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R (R Z4522 u45 45) u109 109),(R (R (R Z7482 u64 64) u80 80) u128 128),Z493⟩,⟨Z1569,Z5249,Z1569,Z1569⟩,⟨Z2446,Z5815,Z2446,Z2446⟩,⟨Z3325,(R Z6886 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z716,(R Z4904 u86 86),(R (R Z7747 u64 64) u128 128),Z716⟩,⟨(R u68 Z1851 68),(R (R Z5359 u90 90) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2670,Z6022,Z2670,Z2670⟩,⟨Z3589,Z7051,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2050,(R Z5502 u91 91),Z2050,Z2050⟩,⟨Z2865,(R Z6578 u95 95),Z2865,Z2865⟩⟩,⟨⟨Z310,Z4250,(R (R Z7391 u64 64) u128 128),Z310⟩,⟨Z1364,(R (R Z5161 u86 86) u120 120),Z1364,Z1364⟩,⟨Z2228,Z5697,Z2228,Z2228⟩,⟨Z3072,(R Z6780 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4624 u45 45) u109 109),(R (R Z7530 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),Z5278,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R (R Z5831 u45 45) u109 109),Z2485,Z2485⟩,⟨Z3390,(R Z6923 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4929 u45 45) u109 109),(R Z7785 u95 95),(R u14 Z762 14)⟩,⟨(R u117 Z1913 117),(R (R (R Z5392 u45 45) u90 90) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,Z6126,Z2707,Z2707⟩,⟨Z3644,(R Z7071 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3884,(R Z7263 u95 95),(R u4 Z149 4)⟩,⟨Z1130,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1130,Z1130⟩,⟨(R Z2082 u120 120),Z5540,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2931 121),(R Z6678 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4309 u90 90),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z341 4)⟩,⟨Z1450,(R Z5186 u86 86),Z1450,Z1450⟩,⟨Z2261,(R (R Z5731 u45 45) u109 109),Z2261,Z2261⟩,⟨(R Z3104 u128 128),Z6812,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4644 u45 45) u109 109),(R (R Z7617 u64 64) u128 128),(R u14 Z602 14)⟩,⟨(R u106 Z1755 106),Z5297,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,Z5854,Z2581,Z2581⟩,⟨Z3491,(R (R Z6958 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z4951 u90 90),(R (R Z7826 u64 64) u128 128),Z882⟩,⟨Z1961,(R Z5417 u90 90),Z1961,Z1961⟩,⟨(R u117 Z2737 117),Z6226,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,Z7096,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4129 u86 86) u91 91),(R (R Z7298 u80 80) u95 95),(R u68 Z171 68)⟩,⟨(R Z1181 u95 95),(R (R Z5093 u86 86) u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2175 106),(R Z5573 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z6732,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4406 u120 120),(R (R (R Z7458 u47 47) u80 80) u95 95),(R u1 Z398 1)⟩,⟨Z1507,(R Z5213 u91 91),Z1507,Z1507⟩,⟨(R u106 Z2284 106),(R (R Z5793 u45 45) u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3206 u128 128),(R Z6850 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4680 u120 120),(R (R Z7677 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1814,(R (R Z5322 u90 90) u91 91),Z1814,Z1814⟩,⟨Z2635,Z5958,Z2635,Z2635⟩,⟨Z3546,Z7010,Z3546,Z3546⟩⟩,⟨⟨Z966,Z4978,Z966,Z966⟩,⟨Z1984,(R Z5451 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R Z6310 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,(R Z7139 u95 95),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R (R Z7151 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z4998 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2002 u47 47),(R Z5457 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2759 53),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4143 u86 86),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5099 u86 86) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2180 106),(R Z5583 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2973 121),Z6737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4481 u45 45) u109 109),(R (R Z7464 u46 46) u80 80),(R u65 Z422 65)⟩,⟨Z1518,(R Z5220 u91 91),Z1518,Z1518⟩,⟨Z2388,Z5800,Z2388,Z2388⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4690,(R (R Z7696 u64 64) u128 128),(R (R u14 Z675 14) u46 46)⟩,⟨(R u4 Z1822 4),(R (R (R Z5332 u45 45) u90 90) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z5974,Z2648,Z2648⟩,⟨Z3566,(R (R Z7030 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7186,(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5029 u45 45) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2027,(R Z5488 u91 91),Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4199,Z7360,(R (R Z275 u78 78) u86 86)⟩,⟨Z1310,(R Z5135 u86 86),Z1310,Z1310⟩,⟨(R Z2215 u47 47),(R (R Z5682 u45 45) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R Z6764 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,Z4549,(R (R (R Z7488 u64 64) u80 80) u128 128),Z517⟩,⟨(R Z1574 u32 32),Z5255,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2451 u109 109),(R (R Z5820 u45 45) u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3341,Z6899,Z3341,Z3341⟩⟩,⟨⟨Z742,(R Z4912 u86 86),(R Z7764 u46 46),Z742⟩,⟨(R u68 Z1860 68),(R (R Z5369 u90 90) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,Z6074,Z2677,Z2677⟩,⟨Z3596,Z7057,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,Z5048,Z1082,Z1082⟩,⟨Z2058,(R (R Z5524 u45 45) u109 109),Z2058,Z2058⟩,⟨(R Z2883 u64 64),Z6630,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z323,(R Z4277 u90 90),(R (R Z7397 u64 64) u128 128),Z323⟩,⟨Z1403,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1403,Z1403⟩,⟨Z2235,(R Z5704 u120 120),Z2235,Z2235⟩,⟨Z3087,(R Z6787 u80 80),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4630 u45 45) u109 109),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5836 u45 45) u109 109),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3427,(R Z6933 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z811,Z4935,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z811⟩,⟨Z1943,(R Z5397 u90 90),Z1943,Z1943⟩,⟨(R Z2717 u120 120),(R Z6154 u46 46),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3672,(R Z7077 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4087,(R (R Z7282 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1146,(R Z5072 u86 86),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5559 u45 45) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4338 u45 45) u91 91) u109 109),(R Z7439 u80 80),(R u4 Z352 4)⟩,⟨Z1473,(R Z5194 u90 90),Z1473,Z1473⟩,⟨(R u106 Z2269 106),(R Z5739 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z639,Z4649,(R (R Z7632 u64 64) u128 128),Z639⟩,⟨Z1782,Z5306,Z1782,Z1782⟩,⟨Z2602,Z5860,Z2602,Z2602⟩,⟨Z3528,Z6980,Z3528,Z3528⟩⟩,⟨⟨(R Z914 u90 90),(R Z4959 u91 91),(R (R Z7836 u64 64) u128 128),(R Z914 u90 90)⟩,⟨Z1967,(R Z5424 u91 91),Z1967,Z1967⟩,⟨(R u117 Z2742 117),Z6254,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3729,(R Z7119 u95 95),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3797,Z7161,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5004 u45 45) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2009,(R Z5475 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2763 53),Z6362,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4161 u86 86),(R Z7317 u47 47),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2184 106),Z5657,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6742,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R Z7469 u80 80),(R u65 Z430 65)⟩,⟨(R u96 Z1530 96),Z5226,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2433,Z5806,Z2433,Z2433⟩,⟨(R Z3237 u47 47),(R (R Z6877 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z705,Z4697,(R (R Z7722 u64 64) u128 128),Z705⟩,⟨(R u4 Z1831 4),(R Z5338 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,Z5992,Z2661,Z2661⟩,⟨Z3575,(R (R Z7036 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z7191 u80 80),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5033 u45 45) u109 109),Z1023,Z1023⟩,⟨Z2032,(R Z5493 u91 91),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6526,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R (R Z4221 u45 45) u109 109),(R (R Z7366 u46 46) u95 95),Z281⟩,⟨Z1314,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1314,Z1314⟩,⟨Z2220,(R (R Z5686 u45 45) u109 109),Z2220,Z2220⟩,⟨(R u121 Z3036 121),Z6769,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,Z4604,Z7506,Z541⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z5260 u45 45) u109 109),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨Z2472,(R (R (R Z5824 u45 45) u109 109) u120 120),Z2472,Z2472⟩,⟨Z3355,Z6907,Z3355,Z3355⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R Z4917 u86 86) u120 120),(R (R Z7768 u64 64) u128 128),(R (R Z752 u80 80) u95 95)⟩,⟨Z1871,(R Z5385 u90 90),Z1871,Z1871⟩,⟨Z2683,(R (R Z6098 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3613,(R Z7064 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R (R Z7247 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5054,Z1093,Z1093⟩,⟨Z2067,Z5529,Z2067,Z2067⟩,⟨(R u57 Z2920 57),Z6654,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z330,(R Z4289 u90 90),(R Z7406 u80 80),Z330⟩,⟨(R Z1415 u32 32),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z5722,Z2239,Z2239⟩,⟨Z3094,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4636 u45 45) u109 109) u120 120),Z7582,(R u68 Z580 68)⟩,⟨(R Z1738 u42 42),(R (R (R Z5288 u45 45) u109 109) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5842,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,(R Z6940 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z4940 u90 90),Z7803,(R u65 Z845 65)⟩,⟨(R Z1948 u46 46),(R Z5402 u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,Z7084,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4102,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1161,(R (R (R (R Z5080 u45 45) u86 86) u90 90) u109 109),Z1161,Z1161⟩,⟨(R u106 Z2163 106),(R (R Z5563 u45 45) u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2941 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4354 u91 91) u120 120),(R (R Z7444 u80 80) u95 95),(R u68 Z367 68)⟩,⟨(R Z1496 u95 95),(R (R (R Z5200 u45 45) u90 90) u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2274,Z5746,Z2274,Z2274⟩,⟨(R Z3180 u64 64),Z6834,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4666,(R (R Z7651 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1790,(R (R Z5313 u90 90) u91 91),Z1790,Z1790⟩,⟨Z2610,(R Z5865 u120 120),Z2610,Z2610⟩,⟨Z3534,Z6999,Z3534,Z3534⟩⟩,⟨⟨Z935,(R Z4964 u91 91),(R (R Z7842 u64 64) u128 128),Z935⟩,⟨Z1971,(R Z5443 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z6270,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,(R (R Z7127 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z5008 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2014,(R Z5479 u91 91),Z2014,Z2014⟩,⟨(R (R Z2805 u86 86) u120 120),Z6425,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4173 u86 86) u120 120),(R Z7334 u95 95),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R Z5113 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2188 106),Z5661,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3001 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4506,(R (R Z7475 u46 46) u80 80),(R u14 Z452 14)⟩,⟨Z1566,(R Z5231 u120 120),Z1566,Z1566⟩,⟨Z2437,(R Z5812 u120 120),Z2437,Z2437⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z710,(R Z4718 u120 120),(R (R (R Z7731 u47 47) u64 64) u128 128),Z710⟩,⟨(R u4 Z1837 4),(R Z5356 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z6010,Z2666,Z2666⟩,⟨Z3582,(R Z7044 u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R Z7197 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5038 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2044,(R Z5497 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2847 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z304,(R Z4238 u120 120),(R (R Z7376 u64 64) u128 128),Z304⟩,⟨Z1349,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1349,Z1349⟩,⟨Z2224,Z5693,Z2224,Z2224⟩,⟨Z3062,Z6777,Z3062,Z3062⟩⟩,⟨⟨Z546,Z4614,Z7514,Z546⟩,⟨Z1659,(R Z5264 u120 120),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5828 u45 45) u109 109) u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3382,(R Z6914 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R Z4922 u91 91),(R (R Z7779 u47 47) u95 95),(R (R Z756 u80 80) u95 95)⟩,⟨(R u117 Z1903 117),(R Z5389 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,Z6108,Z2694,Z2694⟩,⟨Z3637,(R Z7068 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3881,(R Z7260 u95 95),(R u4 Z146 4)⟩,⟨Z1101,(R Z5061 u86 86),Z1101,Z1101⟩,⟨(R Z2079 u120 120),Z5535,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4298 u90 90) u120 120),(R Z7412 u80 80),(R u4 Z335 4)⟩,⟨(R u96 Z1439 96),(R Z5177 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,(R (R (R Z5728 u45 45) u109 109) u120 120),Z2248,Z2248⟩,⟨(R Z3101 u128 128),Z6798,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4641 u45 45) u109 109),(R Z7599 u95 95),(R u68 Z592 68)⟩,⟨(R u106 Z1746 106),Z5292,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5848 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z859,(R (R Z4948 u90 90) u120 120),(R (R (R Z7816 u47 47) u64 64) u128 128),Z859⟩,⟨Z1952,(R Z5411 u90 90),Z1952,Z1952⟩,⟨(R u53 Z2732 53),Z6196,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R Z7091 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4122 u86 86),(R Z7295 u80 80),(R u68 Z168 68)⟩,⟨(R Z1177 u95 95),(R (R Z5088 u86 86) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2169 106),(R Z5568 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2945 121),Z6725,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4394,(R (R Z7455 u80 80) u95 95),(R Z384 u80 80)⟩,⟨Z1500,(R Z5206 u90 90),Z1500,Z1500⟩,⟨(R u106 Z2280 106),(R (R Z5790 u45 45) u109 109),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3203,(R Z6845 u47 47),Z3203,Z3203⟩⟩,⟨⟨(R u14 Z655 14),Z4674,Z7661,(R u14 Z655 14)⟩,⟨Z1805,(R (R (R (R Z5319 u45 45) u90 90) u91 91) u109 109),Z1805,Z1805⟩,⟨Z2632,(R Z5869 u120 120),Z2632,Z2632⟩,⟨Z3540,(R (R Z7006 u47 47) u95 95),Z3540,Z3540⟩⟩,⟨⟨Z944,Z4972,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z944⟩,⟨Z1975,(R Z5448 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2751 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,Z7135,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,Z7178,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5024,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2023,(R (R (R (R Z5484 u45 45) u91 91) u109 109) u120 120),Z2023,Z2023⟩,⟨(R u53 Z2809 53),Z6469,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4186 u86 86),Z7351,(R u14 Z243 14)⟩,⟨Z1300,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1300,Z1300⟩,⟨Z2197,Z5678,Z2197,Z2197⟩,⟨(R u57 Z3011 57),Z6759,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z499,Z4528,(R (R (R Z7483 u46 46) u47 47) u80 80),Z499⟩,⟨Z1570,(R (R Z5250 u45 45) u109 109),Z1570,Z1570⟩,⟨Z2447,Z5816,Z2447,Z2447⟩,⟨Z3331,(R Z6892 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z717,(R (R Z4905 u86 86) u90 90),(R (R Z7753 u64 64) u128 128),Z717⟩,⟨(R u68 Z1853 68),(R Z5361 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R Z6026 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3591,(R (R Z7052 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,Z7205,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5043 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,(R (R Z5505 u91 91) u120 120),Z2052,Z2052⟩,⟨Z2878,(R (R Z6589 u47 47) u95 95),Z2878,Z2878⟩⟩,⟨⟨Z315,Z4251,(R (R Z7392 u46 46) u47 47),Z315⟩,⟨Z1365,(R Z5162 u86 86),Z1365,Z1365⟩,⟨Z2230,(R Z5698 u120 120),Z2230,Z2230⟩,⟨(R Z3073 u64 64),(R Z6781 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4625 u45 45) u109 109),(R Z7533 u95 95),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),Z5279,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R (R (R Z5832 u45 45) u109 109) u120 120),Z2491,Z2491⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩,⟨⟨Z765,Z4930,(R (R (R Z7786 u64 64) u95 95) u128 128),Z765⟩,⟨(R Z1919 u109 109),(R (R (R (R Z5393 u45 45) u90 90) u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2713 u120 120),Z6132,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3645,(R Z7072 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3885,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u4 Z150 4)⟩,⟨Z1132,(R Z5066 u86 86),Z1132,Z1132⟩,⟨Z2083,(R (R Z5551 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4327 u91 91),(R Z7423 u80 80),(R u4 Z345 4)⟩,⟨Z1469,(R (R Z5188 u86 86) u120 120),Z1469,Z1469⟩,⟨(R Z2264 u42 42),Z5732,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6818,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4645 u45 45) u109 109),(R (R Z7622 u64 64) u128 128),(R u14 Z605 14)⟩,⟨Z1761,(R Z5299 u120 120),Z1761,Z1761⟩,⟨Z2582,Z5855,Z2582,Z2582⟩,⟨Z3501,Z6965,Z3501,Z3501⟩⟩,⟨⟨Z885,(R Z4952 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),Z885⟩,⟨Z1962,(R Z5419 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2738 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R Z7098 u95 95),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4130 u86 86) u91 91),(R Z7301 u80 80),(R u68 Z172 68)⟩,⟨Z1182,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z1182,Z1182⟩,⟨(R u106 Z2176 106),Z5574,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),(R Z6733 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4413,(R (R Z7459 u80 80) u95 95),(R u1 Z402 1)⟩,⟨(R u14 Z1508 14),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2287,(R (R Z5794 u45 45) u109 109),Z2287,Z2287⟩,⟨(R Z3207 u128 128),(R (R Z6853 u47 47) u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4681,(R (R Z7681 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1815,(R (R Z5325 u90 90) u91 91),Z1815,Z1815⟩,⟨Z2639,Z5962,Z2639,Z2639⟩,⟨Z3547,(R (R Z7015 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z967 u91 91),Z4991,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1990,(R Z5452 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2755 53),(R Z6312 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3783,(R Z7140 u95 95),Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30864 ok30864)
