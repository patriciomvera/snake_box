import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25528 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 138553901154406) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1022425977399590938) (lf 127007486173379) (lf 127007486173379)) (lf 16980484325)) (node (node (lf 1812045835) (lf 1026907585385365534) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 9371756733043346669614) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945547) (lf 1044959920871243838) (lf 122609573945547) (lf 122609573945547)) (lf 1024117)) (node (node (lf 12013723795) (lf 102263507550266) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1144039658134208566) (lf 31339772698647) (lf 31339772698647)) (node (lf 712789) (lf 990893083023835156) (lf 712789) (lf 712789)) (lf 3195139)) (node (node (lf 105014032031895) (lf 113261777895476) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341883) (lf 8486529212276024311894) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 140752253747248) (lf 128108474179749) (lf 128108474179749)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 927828390697353246) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 140752723410980) (lf 7047094345) (lf 7047094345)) (lf 1958063)) (node (node (lf 9887797121270329483268) (lf 1144008872278605868) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 918829987938271278) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 124809469722718) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 1237015) (lf 139646903238740) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 9298122885732774887482) (lf 12416614568) (lf 12416614568)) (node (lf 16913244364) (lf 140752253534230) (lf 16913244364) (lf 16913244364)) (lf 3260685)) (node (node (lf 794655) (lf 15301640246) (lf 794655) (lf 794655)) (node (lf 140200551768223) (lf 1022418279878557708) (lf 140200551768223) (lf 140200551768223)) (node (lf 8781695141208057757862) (lf 1153043562746331192) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522881))) (node (node (node (lf 122887) (lf 12080021511) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 783720898799976492) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 124809335144496) (lf 13893197963) (lf 13893197963)) (lf 1153052362330144976)) (node (node (lf 113811198828687) (lf 1035923580733145134) (lf 113811198828687) (lf 113811198828687)) (node (lf 3691405347) (lf 837768493180338228) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 140752253452300) (lf 6107619411) (lf 6107619411)) (lf 1007675)) (node (node (lf 12416393365) (lf 10603642910) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276715) (lf 113256140800078) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909873183) (lf 1153018272636338212) (lf 52232909873183) (lf 52232909873183)) (lf 3326231)) (node (node (lf 88255274414891845003001860) (lf 125358016593996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 124809334865934) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 1044957174105440350) (lf 893027) (lf 893027)) (lf 3342673))) (node (node (node (lf 1253511) (lf 1089632) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 918828888426643500) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 140749837197368) (lf 130306155323533) (lf 130306155323533)) (lf 2056437)) (node (node (lf 9731956877) (lf 1144013270325116980) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 112155823800374) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839052823) (lf 7010591488410552565774) (lf 5839052823) (lf 5839052823)) (lf 14093884496544902529118)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1135024762163740756) (lf 8389107765) (lf 8389107765)) (node (lf 827491) (lf 7674674293757002055728) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 56628540137507) (lf 14362083414) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840344261) (lf 1022407285433204758) (lf 125907840344261) (lf 125907840344261)) (lf 1958059) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 9371720695450234617886) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1044959918455324698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484269)) (node (node (lf 10403029131) (lf 810742494416699399) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 1035923578652377134) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 1022439174357893188) (lf 122609573945487) (lf 122609573945487)) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 1144016568860000314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 7896125300132025040954) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794709) (lf 990876590483390486) (lf 794709) (lf 794709)) (lf 3514795)) (node (node (lf 122608365592731) (lf 12080382004) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 138546787385434) (lf 4228243487) (lf 4228243487)) (node (lf 9003056068993060733092) (lf 7674692312553558081592) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 86867861733406) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1022421580158320678) (lf 15638012103) (lf 15638012103)) (lf 17114718415)) (node (node (lf 918813498284261508) (lf 837765192095219717) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 1144009971320127534) (lf 3288703017) (lf 3288703017)) (node (lf 12396644407632502259728) (lf 1044959923018727518) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523800631)) (node (node (lf 10256777044238822162438) (lf 9060483162) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716906541208) (lf 1135009369001033786) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034775) (lf 1153018271965249562) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 11208532131) (lf 12482936890) (lf 11208532131) (lf 11208532131)) (node (lf 139650795946142) (lf 1022425976460066828) (lf 139650795946142) (lf 139650795946142)) (node (lf 7047274597) (lf 1153029269363392572) (lf 7047274597) (lf 7047274597)) (lf 3260741))) (node (node (node (lf 1171591) (lf 442375) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 9371729710346070769708) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 140749300523056) (lf 44535388872717) (lf 44535388872717)) (lf 1153052362061512880)) (node (node (lf 7600842271574581174406) (lf 837768495663366196) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550824099) (lf 98962489638964) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 6789077437138304417806) (lf 14430134467) (lf 14430134467)) (lf 2072701)) (node (node (lf 50031738707987) (lf 10603937822) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 8412679181188222074958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 1153024869706203172) (lf 140202699579599) (lf 140202699579599)) (lf 3277083)) (node (node (lf 99517413499043) (lf 13825163342) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1022407285298987028) (lf 14161584323) (lf 14161584323)) (lf 909387) (lf 3211609))) (node (node (node (lf 1253509) (lf 15301640199) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1135001672419541036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 1022424880169648188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056439)) (node (node (lf 14026940557) (lf 8926167094) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 117653516222518) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1153025967741452302) (lf 118211661586583) (lf 118211661586583)) (lf 115457101795695841518534718)) (node (node (lf 6375596059) (lf 126455380754476) (lf 6375596059) (lf 6375596059)) (node (lf 139100906021045) (lf 138546787336276) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 7231970450385677025328) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 88859811120682653817520134) (lf 139652339056726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 1022425977131155478) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1663147) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 9371756724247253647390) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1022420480512458788) (lf 4899528773) (lf 4899528773)) (lf 7449927759)) (node (node (lf 11476787339) (lf 927836090164428844) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 7600896323561772761134) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 124809335324742) (lf 122609439662223) (lf 122609439662223)) (lf 7852564533)) (node (node (lf 10182981059645083369476) (lf 117656670355540) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 963872580610719802) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 1153018271696814102) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 122608365592719) (lf 139650057355316) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705591) (lf 1144052852273938528) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 990896383974686776) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723))) (node (node (node (lf 106501) (lf 117656670355463) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 1026907583170691102) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 124809335062566) (lf 1663051) (lf 1663051)) (lf 17248936113)) (node (node (lf 1171471) (lf 927837189676056622) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1035923578652721198) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 6789194529629104635916) (lf 14027448521) (lf 14027448521)) (lf 17114783959)) (node (node (lf 118208171532435) (lf 139647037456480) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 9372080998813587701818) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 1153022670011826202) (lf 53332690001999) (lf 53332690001999)) (lf 3227925)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 1044959917515800588) (lf 4228325425) (lf 4228325425)) (node (lf 7047258153) (lf 140752253845564) (lf 7047258153) (lf 7047258153)) (lf 3260743))) (node (node (node (lf 139271) (lf 12483354682) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 94564442882092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 1022421581366280248) (lf 121510062301387) (lf 121510062301387)) (lf 958515)) (node (node (lf 139279) (lf 963869285229969460) (lf 139279) (lf 139279)) (node (lf 33538930286629) (lf 1035926877187604532) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933397) (lf 6789095451536813932558) (lf 5704933397) (lf 5704933397)) (lf 1711436586065690684)) (node (node (lf 102815008776339) (lf 138549069316126) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 1144027563506221134) (lf 1548349) (lf 1548349)) (node (lf 139652943757518) (lf 990893084231794726) (lf 139652943757518) (lf 139652943757518)) (lf 3277089)) (node (node (lf 6641602578041397330052) (lf 14362001492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 614443) (lf 3342681))) (node (node (node (lf 1384593) (lf 15436144742) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 94564443177004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1044959920737026108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419)) (node (node (lf 1812111379) (lf 9060483126) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 138546787287094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1153035863346249742) (lf 135804116066455) (lf 135804116066455)) (lf 141304358756543)) (node (node (lf 4228112399) (lf 11677384750) (lf 4228112399) (lf 4228112399)) (node (lf 1135011022429913260) (lf 1135033558256894036) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 990896383437815856) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 127005338427555) (lf 17046683738) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1044959918186889238) (lf 56630687948871) (lf 56630687948871)) (lf 7315693613) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 837756397747126302) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 1022431475628900388) (lf 5436416069) (lf 5436416069)) (lf 7449731119)) (node (node (lf 7453250302387237781643) (lf 94564442800135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 837765194645454894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 124809335406672) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16443547829)) (node (node (lf 83572884127876) (lf 125353251864660) (lf 83572884127876) (lf 83572884127876)) (node (lf 466999) (lf 1135009369000935482) (lf 466999) (lf 466999)) (node (lf 104576584825607806998102042) (lf 990896381692985366) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 999903581552459918) (lf 688182) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216672815) (lf 1022401787203895308) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 1153030368606601272) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1155205) (lf 11678031918) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 1144001175227203614) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022418282294476848) (lf 13893214411) (lf 13893214411)) (lf 17248886993)) (node (node (lf 81605370651179753903570950) (lf 95666437832750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 963869282075590708) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 6936804511016068513804) (lf 941365585509941392) (lf 941365585509941392)) (lf 1693418338862825528)) (node (node (lf 963857191877664902) (lf 1144040758115811430) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559979) (lf 1026932871938179148) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 999920073890840602) (lf 69825498701855) (lf 69825498701855)) (lf 3211543)) (node (node (lf 55528894308389) (lf 113263388508236) (lf 55528894308389) (lf 55528894308389)) (node (lf 499769) (lf 1022418280012775438) (lf 499769) (lf 499769)) (node (lf 15638241481) (lf 140752253861950) (lf 15638241481) (lf 15638241481)) (lf 3490125))) (node (node (node (lf 598057) (lf 14362402902) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 7896044227642150830124) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 120958627897400) (lf 130306155323589) (lf 130306155323589)) (lf 811059)) (node (node (lf 5435957261) (lf 98962489376775) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 102260621656118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376054867) (lf 1153006176531857422) (lf 6376054867) (lf 6376054867)) (lf 9445872513900345131228)) (node (node (lf 102265185853586) (lf 102266124582956) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504365) (lf 117653784674388) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 999920074696146982) (lf 6510338129) (lf 6510338129)) (lf 3260709)) (node (node (lf 8412526040113757855876) (lf 15435874388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 1022439171136667668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941707) (lf 3473755))) (node (node (node (lf 1646761) (lf 17046683653) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 1135001672419639340) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 1022424880303865918) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 10403094675) (lf 139646903238710) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 125351037239350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1153043559927758862) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099197104318)) (node (node (lf 34636696870935) (lf 139649654702126) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564735) (lf 1144031961552732246) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1153030368069730352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413)) (node (node (lf 1035923583082487942) (lf 17046683744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 828747000475746330) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941733) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3539315) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 139653412798566) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1022431474957811738) (lf 127008023044291) (lf 127008023044291)) (lf 15906676941)) (node (node (lf 1812062219) (lf 1144001175697211422) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 837765192095285294) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 1022425980218163268) (lf 114912858300559) (lf 114912858300559)) (lf 958565)) (node (node (lf 14161207443) (lf 102263507599418) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1135033558256894006) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272585) (lf 1153022669609173012) (lf 6510272585) (lf 6510272585)) (lf 3260675)) (node (node (lf 122606218076311) (lf 12080283700) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 9371972927815693402198) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041039229124) (lf 1153043562209460272) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 927828391100006430) (lf 15637815465) (lf 15637815465)) (node (lf 860233) (lf 1022413883576811558) (lf 860233) (lf 860233)) (lf 17114718439)) (node (node (lf 112711552835723) (lf 1144008872412823596) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 927837186387722286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 127558584336488) (lf 53331750412365) (lf 53331750412365)) (lf 974903)) (node (node (lf 47832447049751) (lf 117656804655190) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416614552) (lf 102261024571450) (lf 12416614552) (lf 12416614552)) (node (lf 16913244364) (lf 1153043560464629782) (lf 16913244364) (lf 16913244364)) (lf 3293453)) (node (node (lf 794641) (lf 15435874358) (lf 794641) (lf 794641)) (node (lf 105015844126878) (lf 1022420478901846028) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076843046387410583718) (lf 1153049060304551992) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3547567))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 7895990184446622285868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1044959919931719728) (lf 927853687049044106) (lf 927853687049044106)) (lf 1153052362330144944)) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 1153002877996924942) (lf 6107586627) (lf 6107586627)) (lf 2072827)) (node (node (lf 101165338640532) (lf 102265185058846) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015911276699) (lf 1135020364117213262) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451359) (lf 6936804524210208047140) (lf 69825364451359) (lf 69825364451359)) (lf 3162395)) (node (node (lf 88255274414894044026257412) (lf 138552156323916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4765294659) (lf 1044959917650018318) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 140752388325470) (lf 893003) (lf 893003)) (lf 3162451))) (node (node (node (lf 1384583) (lf 786439) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 9298077842039919706156) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 140752723574840) (lf 121509793800333) (lf 121509793800333)) (lf 2007267)) (node (node (lf 11879456911) (lf 102263507337270) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 112156629106742) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 1153022669206519822) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902529086)) (node (node (lf 2080595991) (lf 11543461932) (lf 2080595991) (lf 2080595991)) (node (lf 8389107757) (lf 6443188308) (lf 8389107757) (lf 8389107757)) (node (lf 843875) (lf 990893084902883376) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1022408384944848918) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859787) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 9371729702649489375262) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1022408385884373028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906480301)) (node (node (lf 11476770955) (lf 94566925910060) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 1135002771930923054) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 1044959921273897028) (lf 131405666967695) (lf 131405666967695)) (lf 8389566549)) (node (node (lf 1220629) (lf 112159112200268) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 918836585008037946) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696393) (lf 8191048005539336503318) (lf 696393) (lf 696393)) (lf 3547567)) (node (node (lf 105014031999119) (lf 125356405981236) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 139646433230938) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 990895284463042616) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 1035914782559600670) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1022424878693253158) (lf 14027399365) (lf 14027399365)) (lf 17114718383)) (node (node (lf 7527046280383705464964) (lf 837765197128482862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 963865984212058158) (lf 3288702993) (lf 3288702993)) (node (lf 12396644407632368042000) (lf 140752723886174) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798647)) (node (node (lf 10256777044239291965446) (lf 125353251864672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1531963) (lf 8486529196882861523002) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 6936804518712649908250) (lf 53332690034767) (lf 53332690034767)) (lf 3260687)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (node (lf 4228358201) (lf 1022431474018287628) (lf 4228358201) (lf 4228358201)) (node (lf 57731273498665) (lf 1153030368875036732) (lf 57731273498665) (lf 57731273498665)) (lf 3342661))) (node (node (node (lf 1237127) (lf 1105974) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 7600869300864496861228) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 140754334122032) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1153051262549885104)) (node (node (lf 7600842271574514024582) (lf 927840488210939956) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12550824083) (lf 963869282746941492) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 990874390923231246) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268)) (node (node (lf 50031738707979) (lf 10603986974) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 9371909873022863589454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976598687) (lf 6789194543922755797030) (lf 122609976598687) (lf 122609976598687)) (lf 3178785)) (node (node (lf 125906229436579) (lf 13825212494) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1022408384810631188) (lf 13624729795) (lf 13624729795)) (lf 909355) (lf 3227993))) (node (node (node (lf 1384581) (lf 15301927012) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1144008871808499756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 1022425979681292348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023651)) (node (node (lf 14027202705) (lf 117656670355510) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 6040485942) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1153029266276384782) (lf 135804653068487) (lf 135804653068487)) (lf 141304358953183)) (node (node (lf 2080563215) (lf 138550008840236) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 125351037239380) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 7674692308155511570480) (lf 1892579) (lf 1892579)) (lf 3359023)) (node (node (lf 88859811120685952419553286) (lf 786522) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878649892996) (lf 1022431474689376278) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023323630321834) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 86867056181278) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1022421580024102948) (lf 5436416071) (lf 5436416071)) (lf 7449927727)) (node (node (lf 13624270987) (lf 94566926155820) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 837765193840148526) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 1022439174492110918) (lf 131405532684431) (lf 131405532684431)) (lf 7852433461)) (node (node (lf 1243039680132456452) (lf 6443139077) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 3825655861) (lf 102260621869114) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844703002650) (lf 7010591492808599076886) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 855771350710796430) (lf 12482723894) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576082975) (lf 1022395190134030348) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798886) (lf 1153025970560024632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491))) (node (node (node (lf 172037) (lf 8926265351) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 1026907583170740254) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022439172344627238) (lf 5302231115) (lf 5302231115)) (lf 16040730801)) (node (node (lf 25840603766799) (lf 95663149137925) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 1135002771931267118) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 6936768482219049484300) (lf 14027448465) (lf 14027448465)) (lf 16577781975)) (node (node (lf 711652314142883974) (lf 1035953267547095140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665754) (lf 112156629172300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 1153024869035114522) (lf 69825498701911) (lf 69825498701911)) (lf 3277077)) (node (node (lf 12013887651) (lf 126456320278586) (lf 12013887651) (lf 12013887651)) (node (lf 516153) (lf 140752723214348) (lf 516153) (lf 516153)) (node (lf 13282128667113555558440) (lf 1153043563014766652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293511))) (node (node (node (lf 598023) (lf 13691297868) (lf 598023) (lf 598023)) (node (lf 97318390292645) (lf 1144008871808253996) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1022424879901212728) (lf 114912724082829) (lf 114912724082829)) (lf 974947)) (node (node (lf 5435957263) (lf 98964972716084) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 1135006070466150452) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 7010456380421731205134) (lf 5704818709) (lf 5704818709)) (lf 14020088513050675347516)) (node (node (lf 102815008776331) (lf 139648580960286) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 1026933971449806926) (lf 4094124085) (lf 4094124085)) (node (lf 122609909481630) (lf 8560118003799113007142) (lf 122609909481630) (lf 122609909481630)) (lf 3326241)) (node (node (lf 8412490009117514285188) (lf 737364) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (lf 109412288176133264657432618) (lf 3359067))) (node (node (node (lf 1646737) (lf 16912449541) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 1135001672419590188) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 140752723607612) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 1812127763) (lf 125353251864630) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 139646433132598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 999920073085534222) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204310257855)) (node (node (lf 6375596047) (lf 11677630510) (lf 6375596047) (lf 6375596047)) (node (lf 138551150198964) (lf 1144040757645852756) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 1153025970023153712) (lf 57731139018789) (lf 57731139018789)) (lf 3178801)) (node (node (lf 783718705347707014) (lf 15301640288) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 1022407285701640218) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389501005) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 9371783745845017919518) (lf 11879653541) (lf 11879653541)) (node (lf 598085) (lf 124809335046180) (lf 598085) (lf 598085)) (lf 1958119)) (node (node (lf 1155085) (lf 1026915281966759980) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 8486340039101441851438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1022439175163199568) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543)) (node (node (lf 810731505810817156) (lf 125351037140999) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 1144016568389894202) (lf 3825639465) (lf 3825639465)) (node (lf 16913244364) (lf 1153025968278323222) (lf 16913244364) (lf 16913244364)) (lf 3178765)) (node (node (lf 999903581552427150) (lf 14362001462) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911243935) (lf 1022407284762116108) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805189808295) (lf 990906279579484216) (lf 135805189808295) (lf 135805189808295)) (lf 3408193))) (node (node (node (lf 1220741) (lf 11678048302) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 8486529181489698734110) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1022420481317765168) (lf 13758980291) (lf 13758980291)) (lf 17248886961)) (node (node (lf 113810124972175) (lf 95666437881902) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691421747) (lf 98962086740020) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7674674273965792755724) (lf 1728595) (lf 1728595)) (lf 1024123)) (node (node (lf 963857191810515078) (lf 1144052852743716988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559963) (lf 1035940071327137868) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 140752253567002) (lf 52232909938767) (lf 52232909938767)) (lf 3227927)) (node (node (lf 55528894341157) (lf 117661435084876) (lf 55528894341157) (lf 55528894341157)) (node (lf 499761) (lf 1022420479036063758) (lf 499761) (lf 499761)) (node (lf 15638241449) (lf 999920077514719312) (lf 15638241449) (lf 15638241449)) (lf 3490127))) (node (node (node (lf 9740205152083120275460) (lf 737285) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 97318390243469) (lf 837764095133827116) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 124809335210040) (lf 114912724033677) (lf 114912724033677)) (lf 679987)) (node (node (lf 401425) (lf 1026919677798285319) (lf 401425) (lf 401425)) (node (lf 93091568025198314593337364) (lf 102261024309302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151127) (lf 1153011674090078222) (lf 5839151127) (lf 5839151127)) (lf 9445872513900345131196)) (node (node (lf 102265185853578) (lf 112161729380396) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570860085) (lf 117654187327572) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 1044956070969933862) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 1368103) (lf 16912449620) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1044959918052671508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941675) (lf 3490139))) (node (node (node (lf 7379454317793767374980) (lf 17046757502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 1144008871808598060) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1022431477373730878) (lf 52232104501263) (lf 52232104501263)) (lf 1728691)) (node (node (lf 12013707411) (lf 139647037456438) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 126450683084854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1153049057485979662) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9408965512754617893054)) (node (node (lf 52228882915351) (lf 12080037940) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341815) (lf 1026938369496318038) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132901) (lf 8191291214212866113584) (lf 130307766132901) (lf 130307766132901)) (lf 3391797)) (node (node (lf 1035923583015338118) (lf 126459138850916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 1022420479841370138) (lf 118211393167559) (lf 118211393167559)) (lf 2072813) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 139654889193596) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 124809334964250) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909)) (node (node (lf 5033287691) (lf 783720902088310828) (lf 5033287691) (lf 5033287691)) (node (lf 97318524510351) (lf 95663149203502) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945543) (lf 1022431477776384068) (lf 122609573945543) (lf 122609573945543)) (lf 958549)) (node (node (lf 12013756563) (lf 1026922978548154426) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 1144040757645852726) (lf 65424633159703) (lf 65424633159703)) (node (lf 794711) (lf 1153024868632461332) (lf 794711) (lf 794711)) (lf 3326211)) (node (node (lf 105014032031887) (lf 117659824472116) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 125351037239386) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041039229092) (lf 1153049059767681072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 963857187447930910) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1022418281623388198) (lf 13490512069) (lf 13490512069)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 810743599364210734) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 927837187193028654) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 17181671523) (lf 53331750412361) (lf 53331750412361)) (lf 8523800679)) (node (node (lf 10256632915856606773254) (lf 1026938371710943318) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716906541208) (lf 1026922976333529146) (lf 101716906541208) (lf 101716906541208)) (node (lf 16913244364) (lf 6789194537325686030362) (lf 16913244364) (lf 16913244364)) (lf 3162383)) (node (node (lf 158336117096464) (lf 16912449590) (lf 158336117096464) (lf 158336117096464)) (node (lf 139650796044462) (lf 1022421578413490188) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 1153025970828460092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205))) (node (node (node (lf 319495) (lf 442373) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 783720899605282860) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 140749300326448) (lf 1679437) (lf 1679437)) (lf 1071986469257216176)) (node (node (lf 7600770206283894702214) (lf 1144009971924451374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170915) (lf 918833286473154612) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 5682272792713718054926) (lf 6107586579) (lf 6107586579)) (lf 2089211)) (node (node (lf 1269787) (lf 113260301500446) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 963883575995449422) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 990893084097576996) (lf 69825364418639) (lf 69825364418639)) (lf 3195163)) (node (node (lf 88255274414894044227608580) (lf 139651667968076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 140752723230734) (lf 13356277955) (lf 13356277955)) (lf 892971) (lf 3424597))) (node (node (node (lf 1646727) (lf 1106016) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 927836086876094508) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 140749837393976) (lf 130306960629901) (lf 130306960629901)) (lf 2007251)) (node (node (lf 14026940559) (lf 112159112134710) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 113255335444534) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 1153024868229808142) (lf 122609976631495) (lf 122609976631495)) (lf 14093884496544902398014)) (node (node (lf 2080595983) (lf 11543511084) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810925) (lf 125351037190228) (lf 68723570810925) (lf 68723570810925)) (node (lf 811075) (lf 8560118009296671146032) (lf 811075) (lf 811075)) (lf 3391789)) (node (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1022418280549646358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859755) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 810734800788160542) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1022413883442593828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999)) (node (node (lf 13624254603) (lf 837764097616855084) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 1144009971319881774) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 140752723673156) (lf 113813078204559) (lf 113813078204559)) (lf 8389566517)) (node (node (lf 1243022085866012676) (lf 1026932874152804428) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104730989123407757334) (lf 927843783457488954) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794697) (lf 1153006177068728342) (lf 794697) (lf 794697)) (lf 3383707)) (node (node (lf 122606218043535) (lf 126455917625396) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1035953265466703962) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8191201146618365050936) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1134993975838146590) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (lf 16040714415)) (node (node (lf 918828891447050372) (lf 837765192095219719) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 95663954804782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 140753059471464) (lf 14027448525) (lf 14027448525)) (lf 7986667575)) (node (node (lf 87421443301523) (lf 125351037239303) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638710399003) (lf 9371972912422530613306) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 7010591495007622332442) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 12013838499) (lf 12482986042) (lf 12013838499) (lf 12013838499)) (node (lf 4228358193) (lf 124809334849548) (lf 4228358193) (lf 4228358193)) (node (lf 7047274537) (lf 8191291220809935880252) (lf 7047274537) (lf 7047274537)) (lf 3162439))) (node (node (node (lf 1368199) (lf 12482723845) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 810742497369554988) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 846777891659677752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 974965)) (node (node (lf 1187857) (lf 98964972666932) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 98962489688116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 117661905731730) (lf 8191029986742780477454) (lf 117661905731730) (lf 117661905731730)) (lf 14020088513050675347516)) (node (node (lf 10404224882845061103626) (lf 125354929586206) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224218816401005428890) (lf 113256140849230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579551) (lf 8560081975002093977638) (lf 140202699579551) (lf 140202699579551)) (lf 3211553)) (node (node (lf 99517413531813) (lf 138552290541646) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 1022413882368851988) (lf 14161600707) (lf 14161600707)) (lf 811083) (lf 3277145))) (node (node (node (lf 1646725) (lf 15436128358) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 963864884700430380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 1022431477239513148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635)) (node (node (lf 1204243) (lf 8926216246) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 6443139126) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1153030365788028942) (lf 122609976533143) (lf 122609976533143)) (lf 141304358953151)) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 139100905971885) (lf 126450683084884) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 990895283926171696) (lf 1859779) (lf 1859779)) (lf 3408175)) (node (node (lf 96218610196643) (lf 15435874394) (lf 96218610196643) (lf 96218610196643)) (node (lf 1630279) (lf 124809334931478) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 86867861487646) (lf 11879653543) (lf 11879653543)) (node (lf 598087) (lf 1022424878559035428) (lf 598087) (lf 598087)) (lf 8523735119)) (node (node (lf 11476885643) (lf 94566926204972) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 7896044228741662457902) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491791) (lf 1044959921408114758) (lf 131406606491791) (lf 131406606491791)) (lf 16980549861)) (node (node (lf 99516071190675) (lf 8926265428) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 102261024522298) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844702937114) (lf 1153022669743390742) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681)) (node (node (lf 999886538786652302) (lf 13690830902) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705583) (lf 1022398488668962828) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 990899682509619256) (lf 131407277777063) (lf 131407277777063)) (lf 3522875))) (node (node (node (lf 303109) (lf 11543085061) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1035914782559698974) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1044959919260631078) (lf 6107537483) (lf 6107537483)) (lf 17248919761)) (node (node (lf 43433863667727) (lf 95666437783598) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 8486529190285791756334) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 7231916387398939181068) (lf 14027432137) (lf 14027432137)) (lf 139654554501334)) (node (node (lf 7895918115861830975622) (lf 1144039658604183652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550600218) (lf 1135019264605585484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 990896381961420826) (lf 69825498701903) (lf 69825498701903)) (lf 3326229)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516145) (lf 1022408384407977998) (lf 516145) (lf 516145)) (node (lf 15638257893) (lf 1153049060572987452) (lf 15638257893) (lf 15638257893)) (lf 3342663))) (node (node (node (lf 335889) (lf 13825064967) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1022425979412856888) (lf 121509793849485) (lf 121509793849485)) (lf 974931)) (node (node (lf 139277) (lf 98962489376773) (lf 139277) (lf 139277)) (node (lf 31339638464533) (lf 1144013269855109172) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 990876589946519566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304224719069)) (node (node (lf 837756402512576650) (lf 98967589650476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 1035941170838765646) (lf 4094124077) (lf 4094124077)) (node (lf 139652943757470) (lf 1153022670817132582) (lf 139652943757470) (lf 139652943757470)) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 786516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505150531) (lf 1022425976996937748) (lf 55530505150531) (lf 55530505150531)) (lf 1958125) (lf 3391835))) (node (node (node (lf 1384601) (lf 16912523388) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 1026915279752134700) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784583) (lf 140750105829436) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 5570224147) (lf 126452763508790) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 117654187327542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1044956069359321102) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106334)) (node (node (lf 6375858207) (lf 11677728814) (lf 6375858207) (lf 6375858207)) (node (lf 138551150198956) (lf 117654187360342) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 990899681972748336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721)) (node (node (lf 8486285992611741450374) (lf 15435874400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1022408385213284378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389500973) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 918821191845249054) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1022439172210409508) (lf 7047028805) (lf 7047028805)) (lf 2089199)) (node (node (lf 9887652990688889487364) (lf 1135001672419213317) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 9297996778346138517550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 1044959922079203408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1040503)) (node (node (lf 98966046916740) (lf 126452763508820) (lf 98966046916740) (lf 98966046916740)) (node (lf 466997) (lf 963872581281824826) (lf 466997) (lf 466997)) (node (lf 1810636) (lf 8191291199919214952470) (lf 1810636) (lf 1810636)) (lf 3195149)) (node (node (lf 253969) (lf 737334) (lf 253969) (lf 253969)) (node (lf 140200551866543) (lf 1022408384273760268) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 999920075904106552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440961))) (node (node (node (lf 1351813) (lf 12080021509) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 9371972897029367824414) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1022424879364341808) (lf 13758980235) (lf 13758980235)) (lf 15638077617)) (node (node (lf 96217938911371) (lf 95666572099630) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959857203) (lf 98962489393204) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1153022669072302092) (lf 5839167571) (lf 5839167571)) (lf 1040507)) (node (node (lf 10268893333) (lf 94568603549726) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 1135019264605683788) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 6789194542823244169252) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 13690945612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 466993) (lf 1022424877082640398) (lf 466993) (lf 466993)) (node (lf 1049465172316979368) (lf 140752254009424) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244369))) (node (node (node (lf 1106053) (lf 1089626) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 9297996777246626889772) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960662733) (lf 120958628094008) (lf 130306960662733) (lf 130306960662733)) (lf 111830139851395718072385586)) (node (node (lf 663569) (lf 1035926879268028468) (lf 663569) (lf 663569)) (node (lf 93091568007182266614972436) (lf 1035930175722176566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376054855) (lf 1153012773601722382) (lf 6376054855) (lf 6376054855)) (lf 9335178535360133824700)) (node (node (lf 102264984453258) (lf 113261241024556) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860077) (lf 1026938369496236116) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 1153043561538371622) (lf 6510338129) (lf 6510338129)) (lf 3162407)) (node (node (lf 30239724216359) (lf 17046683732) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 140752723279892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958115) (lf 3539291))) (node (node (node (lf 1138699) (lf 86867055984645) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 9298194935630231552044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 124809335259198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 918836587491065914) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 138546787385398) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1153018271562596372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067261)) (node (node (lf 52228882882575) (lf 102266661453876) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 1035945568885276758) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644037) (lf 1153035865627951152) (lf 134705812644037) (lf 134705812644037)) (lf 3424565)) (node (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1022421579353014298) (lf 127008023060679) (lf 127008023060679)) (lf 1941709) (lf 3391859))))) (node (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 774706003769131038) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1022439171539320858) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980484301)) (node (node (lf 9597722763) (lf 810742494416699397) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 95663954509870) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 124809335308356) (lf 114912858267791) (lf 114912858267791)) (lf 958517)) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1144052852273938486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256201) (lf 1153043560330412052) (lf 6510256201) (lf 6510256201)) (lf 3416479)) (node (node (lf 122606218076303) (lf 12080332852) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 126450683084890) (lf 8523341879) (lf 8523341879)) (node (lf 8707908163813707907236) (lf 7010609525898806263864) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473719))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 86867459080222) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1022420480646676518) (lf 14027399367) (lf 14027399367)) (lf 16040911023)) (node (node (lf 774698310208405636) (lf 95666437537838) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719405) (lf 1135002771931168814) (lf 3288719405) (lf 3288719405)) (node (lf 101553310987325458780586000) (lf 17181728988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800663)) (node (node (lf 10256777031044682629126) (lf 1026938369496236039) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416516248) (lf 1035930175722487866) (lf 12416516248) (lf 12416516248)) (node (lf 1826911) (lf 6936768489915630878746) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 2617548835) (lf 17046683702) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044446) (lf 1022424876948422668) (lf 139650796044446) (lf 139650796044446)) (node (lf 1908841) (lf 990899682778054716) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 581639) (lf 1089590) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 9297942734051098345516) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 140752723509296) (lf 42336231399437) (lf 42336231399437)) (lf 1153052362329948336)) (node (node (lf 7600842263877932630150) (lf 98964972421172) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 927840485727911988) (lf 12148170899) (lf 12148170899)) (node (lf 102157552558725185994768402) (lf 6124994650483552600078) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056379)) (node (node (lf 50031738740763) (lf 10603888670) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 963883576398102606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364353055) (lf 1153022670682914852) (lf 69825364353055) (lf 69825364353055)) (lf 3244315)) (node (node (lf 99517145063587) (lf 13825114190) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 140754333843470) (lf 13624713411) (lf 13624713411)) (lf 909411) (lf 3178841))) (node (node (node (lf 1187973) (lf 15301910628) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 927836087681400876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 1022421581634715708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007219)) (node (node (lf 11879456909) (lf 113258623778870) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 113256140750902) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 8191210130727875624974) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544365527102)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 103916399665325) (lf 126450683035732) (lf 103916399665325) (lf 103916399665325)) (node (lf 811043) (lf 1153022671488221232) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056363) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 8412526032412612132894) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 1022418281489170468) (lf 1646665) (lf 1646665)) (lf 8523735143)) (node (node (lf 10403045515) (lf 918828890909671468) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 7527109347266800336942) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 1022431477910601798) (lf 122609439694991) (lf 122609439694991)) (lf 7852564565)) (node (node (lf 1243039678052057092) (lf 113258758144078) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730988573316399126) (lf 9371873833230728282170) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634376) (lf 1153012774138593302) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3178761)) (node (node (lf 122608365592727) (lf 138550545711156) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638576148511) (lf 1135032458745249888) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 1153024871048380472) (lf 57731273252903) (lf 57731273252903)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 3959775243) (lf 86867861782558) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 1022431475763118118) (lf 15638077641) (lf 15638077641)) (lf 17248936145)) (node (node (lf 918828891648401540) (lf 918829990421299246) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 1135002771931217966) (lf 11879702701) (lf 11879702701)) (node (lf 114912858316945) (lf 1153011673955860492) (lf 114912858316945) (lf 114912858316945)) (lf 17114783975)) (node (node (lf 118208171548823) (lf 126452897726560) (lf 118208171548823) (lf 118208171548823)) (node (lf 33539064487963) (lf 9298194943326812946490) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690034719) (lf 990893083426488346) (lf 53332690034719) (lf 53332690034719)) (lf 3195157)) (node (node (lf 11476983971) (lf 12483035194) (lf 11476983971) (lf 11476983971)) (node (lf 516157) (lf 1022439170599796748) (lf 516157) (lf 516157)) (node (lf 7047258185) (lf 1153035866433257532) (lf 7047258185) (lf 7047258185)) (lf 3211591))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 918828887084285996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 1022420481854636088) (lf 114912724082885) (lf 114912724082885)) (lf 958547)) (node (node (lf 1140973581) (lf 98961684070407) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1026919677798645812) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 1153003977508569102) (lf 5704933445) (lf 5704933445)) (lf 1711436586065756220)) (node (node (lf 10404368998033136959498) (lf 126454441230366) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227823600260169882) (lf 1135020364117262414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699514015) (lf 1153018272770555942) (lf 140202699514015) (lf 140202699514015)) (lf 3244321)) (node (node (lf 125906229502117) (lf 139651802185806) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 1022418280415428628) (lf 14161633475) (lf 14161633475)) (lf 811051) (lf 3293529))) (node (node (node (lf 1253521) (lf 15435874311) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 9298122878036193493036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1022439173821022268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603)) (node (node (lf 1543675923) (lf 8926265398) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 126450682986550) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 8191291195521168441358) (lf 135804653068439) (lf 135804653068439)) (lf 141304358887615)) (node (node (lf 6375596055) (lf 98967723868206) (lf 6375596055) (lf 6375596055)) (node (lf 103916332548268) (lf 138546787385428) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 1153024870511509552) (lf 1859747) (lf 1859747)) (lf 3440943)) (node (node (lf 127004935774371) (lf 16912449626) (lf 127004935774371) (lf 127004935774371)) (node (lf 47834058006599) (lf 1022439171270885398) (lf 47834058006599) (lf 47834058006599)) (lf 7315693645) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1144001175226859550) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1022425978070679588) (lf 7047028807) (lf 7047028807)) (lf 8523735087)) (node (node (lf 13624369291) (lf 94564442800133) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 837765194242801710) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 140752723689542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980549813)) (node (node (lf 810731505810817156) (lf 6443139079) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655849) (lf 1035930175722389562) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388194831515674) (lf 1153024868766679062) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 999903581552459926) (lf 13825065014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 1022399588180606988) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 1153029269094957112) (lf 135805324288167) (lf 135805324288167)) (lf 3350935))) (node (node (node (lf 565253) (lf 11543814188) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 1134993975838244894) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 140752723427366) (lf 6107553867) (lf 6107553867)) (lf 15906513073)) (node (node (lf 81604190059559036492267526) (lf 95663149137927) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 797232803100295312) (lf 9371972905825460846638) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 1153018271025725452) (lf 14027432081) (lf 14027432081)) (lf 860217)) (node (node (lf 963853893275631750) (lf 1144039658738401380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 112156629221452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689936415) (lf 8191210137324945391642) (lf 53332689936415) (lf 53332689936415)) (lf 3162391)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (node (lf 4094107697) (lf 1022413881966198798) (lf 4094107697) (lf 4094107697)) (node (lf 15638257833) (lf 999920076306759742) (lf 15638257833) (lf 15638257833)) (lf 3457357))) (node (node (node (lf 598033) (lf 1106004) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 837764094328520748) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1022431476971077688) (lf 121510062301381) (lf 121510062301381)) (lf 974899)) (node (node (lf 3288473613) (lf 98964972765236) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 102260219002934) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8191048001141289992206) (lf 1761367) (lf 1761367)) (lf 141304224522429)) (node (node (lf 86871821664394) (lf 11543167020) (lf 86871821664394) (lf 86871821664394)) (node (lf 8389107771) (lf 1144027563506270286) (lf 8389107771) (lf 8389107771)) (node (lf 139652943691934) (lf 1153025969352065062) (lf 139652943691934) (lf 139652943691934)) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 15301640276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1022431474555158548) (lf 55531042086981) (lf 55531042086981)) (lf 1941731) (lf 3440987))) (node (node (node (lf 1646745) (lf 16912449543) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 1035922479141093420) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 140754334220348) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 10134659219) (lf 138547391594550) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 6443188278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 140752253468686) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099734106302)) (node (node (lf 17044242358287) (lf 138550143057966) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150149804) (lf 1026938369496268886) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076773038304280612) (lf 1153029268558086192) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 1035920284480454790) (lf 16912449632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 1022413882771505178) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315497005) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 927828390294700062) (lf 15637749925) (lf 15637749925)) (node (lf 663625) (lf 1044959919126413348) (lf 663625) (lf 663625)) (lf 1958095)) (node (node (lf 9887797105876965343236) (lf 1135001673023848492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 9371783754641110941742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 140752723771472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974951)) (node (node (lf 98966248267908) (lf 138547391594580) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716906541208) (lf 8412679170193105797178) (lf 101716906541208) (lf 101716906541208)) (node (lf 2064605) (lf 999920073622405142) (lf 2064605) (lf 2064605)) (lf 3244301)) (node (node (lf 6509813777) (lf 786486) (lf 6509813777) (lf 6509813777)) (node (lf 140200551866527) (lf 1022413881831981068) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 140752253812792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729))) (node (node (node (lf 1613957) (lf 12080685108) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 6641611587432091074604) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 1022431476434206768) (lf 13893198019) (lf 13893198019)) (lf 17248690353)) (node (node (lf 113810124955787) (lf 1026916381478387758) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873587) (lf 1144013269854765108) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1153024868095590412) (lf 6107603027) (lf 6107603027)) (lf 1007707)) (node (node (lf 12416393367) (lf 98966650126366) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 113255738146894) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 7231916400593078714404) (lf 69825364451407) (lf 69825364451407)) (lf 3293463)) (node (node (lf 88255274378863047984037892) (lf 13690994764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010416) (lf 1022431474152505358) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909421) (lf 1153043564356943952) (lf 909421) (lf 909421)) (lf 3260753))) (node (node (node (lf 1187975) (lf 737287) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 9371783753541599313964) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1044959920468590648) (lf 121510062301325) (lf 121510062301325)) (lf 2023669)) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 1144016568389681206) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376054807) (lf 1153018271159943182) (lf 6376054807) (lf 6376054807)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 11543412780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074925) (lf 1035945568885194836) (lf 4094074925) (lf 4094074925)) (node (lf 794705) (lf 7231952435987167510576) (lf 794705) (lf 794705)) (lf 3211559)) (node (node (lf 30239724199971) (lf 14362034262) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311491) (lf 1022401787874983958) (lf 125907840311491) (lf 125907840311491)) (lf 1958091) (lf 3318163))) (node (node (node (lf 1006739467) (lf 86870344761374) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 810743596881182766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 1022439173955239998) (lf 114912858300615) (lf 114912858300615)) (lf 2007157)) (node (node (lf 10403111059) (lf 927843786745823290) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1035953265466703926) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510272597) (lf 7231952420594004721684) (lf 6510272597) (lf 6510272597)) (lf 17249059068)) (node (node (lf 87421577519247) (lf 112162266251316) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1144031961552781398) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 999920075367235632) (lf 134705812644005) (lf 134705812644005)) (lf 3522869)) (node (node (lf 2751782949) (lf 139653278580836) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1022424877887946778) (lf 118211393151171) (lf 118211393151171)) (lf 1941677) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p25528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c40dd824e9df333a413b8d56969f14d42968b4e9def110405f8098893b187c24e4ef58c3e10e424d4ef3803a007c0ab495192a206844fb4ef18c3e12b43234eed8ac6184c3558eec9ddf08b4775c3951dd53bb60f185929dd7185c371c6bb0dc53ba634485ed0d9b1aec3664ee7846a09aa772c5a7054a190a3b4c7f90ed13b8e21b8dce9dc30fc46494e87870e0e2c453476b9d0e1daa76fc22d1bf11b3e35d86ce9bb308b46ec4e2f8c36190a371c6cd1c5e1b8a76ec38b070222aa76dc53d0dc13b66410870b077d399e35d8e670d991d9e0dd87669daf0af416c4e339c663b4a76ac22b06aa37e23f1c039007a0abc118826a8ecf1a442b085f1054e08a41af8577049e1f8c40687669d7f0a9c75f4ed385760c4c1834ed18bc2191a3c8c7710f2137d66fa865c9d9f06ec6084ecd83fe30d25bfcb7f00b53b2e142828b069d028602d8b7f01413b2630e86f69d8f00e401e86430bc209aa762c61b0b3d3b0e2a68e7e9d8337bc3cc4ebf845209f23f2c7f90fc93a8e36286c705160e92389c8050e26016a3a9c7c1034a1e5c3a944a989523a8c02d4ebd8fc6203440d4ebb827e01ea75cc28703e93ade3e3873790221cda3fec8190ffa1972754c1a51d521cea75ac7c90e5f204c3974b7f9d4e1c425a5c0ef024d2d1e5a385290a5614b45a54b47968e2d5c29d8b7e968f14f429f8b469c472d342a28b7496f32de42988b50968b14cc29a8b448e3b388c38e4eb3861220a43c2c80d0f091ffe40687ff0cb91dee40c877a9d631ca43e5c8050f953abe3a5872590221c92756c1a51d571f2c754c8050e9d3a9e409871c9d4b1c74409873896ef14b45bb4b498a7a14fc5a4471580b61c543e64ea38e2620143de4dc980920a8a49bc935126e01ea0adcdc9077d05660ad802102b13a861578e9f8c420a7a74ecdcf0d16170c3654335866a1e5428c4207840e06f274dc5f506c61b4274cc2cb0592394a72ec6c50c5639723cac7950f461f7274bc6c50d5e188c37b4e958d820e447374e819d021bda71ac7a30f2938ce3c387ed8ff21fb22e9c5d31c6a1e42411c6c1072238ca3c5c2a704fd1b8e411878b0d7a1b8c32b83309d2737bc40a4e91854a0a6a6fcc6c106f638ca6e6c6c106fe051c6e683330ba237e2747c4c10a521442746c6c1028e14bc28a4dcd86fe3732745c6a50c1e1b82724c0e301891c363868e489d1308841944e87904a1e623a1c8110e853a1638a805a8b3316642de4e838bfa1902740c66f068d1fd63fa85d29cff187437a4e7d8c420a6a40bc6b10de91c1e38388169c831afc21a85f31c8139ee11d85ea9cf310e4060849a9cef1b1c11d839d0c560d1c33786fa8fa720943e94e498d7e145428985c91c911b9e35e86e69ceb18543734de78d8e379a739c61d0df139c640b88190f3539be35486e48e1b1aec41188270e1a1c1c40a87d50a2a144c2e1864f0d9539b6363839f0df513ee363839f0c3a1bea0f6c1ed054513d627d866d09e939ae30f85ea9cd3110421f802c9ccf38e4732c6bd0d4a183c3714e638ad6189420286b30b49398621c8e429cbf1bf437b4e5d873a1bda72dc219042616126e8c56b0ade07d23f9c5d304fa1fcc40c876c8fb715a43338dd11bfe08642c247098e121f6a72cc53f0d7a395c36588150e1a1f4c41187a09caf14fc21b86150d7a193432786e11bd6144272ac8190fa9394e21e843b005937ae6f587d49ca300a40ab4e4f8cfa393604b83cf020e00b2725c36b0c1209a2724c6550dc1391e2b6856f00591ede3fc87b69c8b05440a9802c9c87182c70b4e41904e1c1c3ea88230e1a2054365864f0a2138fe35e86e29c7b15a434a86010b0938ee060823b07360a7a71cce2f104538de116827c9c6b1fe43fa4e33857e0cc2370c6bd0dc138c63e98e2f904a20523b8c7f90ee138b63b887f9105538ae02681f30c4e37fa38ac7f70e2938a61e2840885f700f410981a903a90bc6178866705f5389e0268215050e07ca053c03904be029a712c72f1c47204c3a640fd81fa03ec33e4e2185860d1a70fc621015e029c2fe808d047a17aa70ec03b028201ea707c5990852383a70dc1a903a5386610a821304d1385e36382350bd5385621c85ea9c1f01347074e13809a085c03d411781f2045a708c0f90282045a707c1f70056102a272c4eb09ca19f2703c0391c0d383636383a69c1715ac36286af0cf938261318e009c0f03e417481169c0b38040548e038c1609a2700c039014d1d5e40987569bff084c02681a903ed37f61438dfb809a08540fc47ad90221eb26fcc65b0a2d37de36186010d2a1b6a3fdc42f00f51b4e6fb86d3102a1c343c587fb0662173c32e4df78b82171432e83311beb1ffc406878e9be703dc08e4df18c5a127a6f7c8250f1537b635e82bf0d520cdc6ed86e29bd71c1c4134de985860be22c1c5690b05379e1a4834b0cce176c36e4de58e7620143944de3854a09423d0c6bd0c2a10dc37086550a211c2e38587a09bc3051c19b4ddf87be00b26eec68d0bea0d943664ddb904e1e3640c878c9bb30af41984dd78d7a1f4c3ea870d0e0e205441386cb0b7e1b826eac6bd0c2e08a437183238ba6209c40c87f286430c8c03a83209ba71a042f986cc9ba30b240fb4dcf8d7e12fc2884dcd8d7e051c19a4dcb854e185c1c583bf0dc637263cc8dc7904a208a6e2c7091059) (q (ReplayFast.packedGroup 6 0x17a41364333857e0cca7c8c77f0cb93e3e21c85529f1b085c0fc4f8b8baa176c4084f898cbe199c37b85e1068d393e315823b10211bbe37786ed1c9e385a7c3c2a7077d3e1671885149f070b0c17a4f81867605627bfc1cf0c0a162a7bec68b1e2e38c46e74f7b8b861b2a7bcc7c50f1d3dde11a83469eeb0b0c33e4f7384760ea27b8c709105a1b927a9c69d1ea53dbe41387070d953db62f686890d953dae04880ca9ed308d47104f67811638027adc69d1eb53d960e482689ec712fc5a54f61880a125a7afc6af0c461bd27a9c6811ea53d762fa83630d993d4e6eb85110b8617243658e390dc12d2e3458b4b1bae14444138f529eb70e343724f598b7e1b827abcdc70a223d4e2e486e08b4716742d185d50c4e396c7a981f29eab38e43664f53835216127a8c3c5080d3d3e3668e9306653d363ff87d70a213d2e10c81f29e93050418f4f4785c2046a7a2ce550a213d0e1ec879700b53d064138e551dc53cfe30086950db13cf66e5849887c3180c1f085828e2f1c2438b4f3b811e030a79cc70710113cde07f8f35827e04ca799c6830b521ae2798c7110ec60792797c29f054208e40fb4f2d8282046a795c23b068d3ca604780ca9e4f16a4737c5ef1cdd3c960e782f29e47209c72a8dce9e4317d43664b4b9caa1c1c5a54f1f8e6e1c1278ec08f01891fd621a87f49e3718ac37c4f198a3a1b6278bc5f30d953c5671886ce9d7317cc75c8e310d953c4e07280c89d97181c36d4ec38c52205a75cc4c11d3b10d42884e9b82da333a747c4370a213a0607f81329cdf0f5c2ba4e5f8c521bd270fc0e30191381611487d09bdb0f142054dcf886a373a6f0c18902ad028601880a0866b1b0419a4dd98d761b4a6e5c0491e252d2e35d8e9c904b00e470f481980723812409c6bd1b9520463628e808f4314fc3d0480d8d823782405c3911bd91eee22887ba900b1b1c76548038d823762400c04316951fe63628ec28fef013475c47f58d7e3a3a103c035040d1fc635d8e9a8fb701343ed47e9827e0c7a0f6c23903d91f863628e5e8fbf1af473745758ac215d2086c033021916462b18590838700d40e141bf806a06fa0e0c035038106f601a81bc87b700dc1ed43d9806e0f621eec03707b90276018809c813f00c404f4129808604a2093c043024d04ae021812a824b010c09241118066044205bc041016d02e602080b883cf01140f341e9808a07a20f2c04503c9044e0198112838b00d40e241eb808a07aa087c033021d0fd602383f487ef011c1fb43f3808e0fca1fcc04707f11b9635e86e48b27158c2c9476590321d923dfc8250fd11e0641287808e071fdc38147a98fee1ea23b0c7f70ec11d663fb87588e431fdc39047758fee1dd2395c7f70e551ec63fb87be8f4f1fdc3d847a3900a1e9a39dc8050e751cc640287308f131e8c3c4477f8f461dfa3dcc7e10f711f463fc87f48f8b2034405477d901a1df23d5c80d0f891e5e3cb87aa8f871e5c3f847c18f2e1f423dac7970f811e963cb87b48eef1f7c3bb47638fbe1d8a3adc7df0eb51c0640987008ebb204c3d2474590261d12263c811098d1c66408875c8cbb200c32e471790021972263c7c3098d016e38c805a8e231c5c02d470f8e22016a382c70f00b5004e38280128e071c0c00947018e02004a781c3d70bde1a3c226809b04de06dc2bc47d590321f5428c4e758d7a39d2198c6c106610cde360833686671b0419946cb8d761b2a368c6bb0da1374e35d8dd28dd31af437445158d7e145228cc6bf0a31144635f85108a271afc28945178d7e145a2bbc5610aed15e62b085789e03013c7804eff80923bfa764c6c51d9139260248e489d8b15ac7624ef5895a3bd2778c5fd1de13a861188ea09ce71b147394e7f8d8a39fa40bc6c5102d38ae1098e2a814f039c0534e5b8ad2396a714c04f1c51392e11a8e4a9c7718b471d4e218d8e388270dc2131c35384601d8e109c1f086470741178076045a703c1411c0d38260448e0883e701340f941f5809a07d20fbc04d03ed07ee02681fa8817013c2054409809e1022203c04f080d1036027840c8def1b1437b46f98d8a1be237ac6c50de91bee36286fa83f301340fc41d3807a074a1a7c6c7069d02b601c80ac815300e405441b58ade06d21e8c56d07a1047601d811c823300ec08c40c78092031a065c049019516962b585a49be700ec6f94135809604d209bc04b026d04ee025813a8273012c09c40c980920322061c0490185031602480c4815700e405540af807202ba08dc03b023504ce0258132823f00ec08f45858ad216122c4c5690b11168e2b585a28b4315ac2d0459f8ad6167a2cec56b0b39074601e81d083b300f40ec41d5807a07520ebc03d03ad0f9601f83e487c700fc1f143e9807e0fa21f3c03f07cd0fae01f83ea868f1b1c1a343498d8e0d221a5c6c706950d36363834c9bbb1aec6ee45878ad2161a2c5c5690b151b7636186dc8db71b0c36d46d98d861b626e8c0491e051f8e2ff87e2995f01346e8424b8496091c6574f1381860244788c0930bd53c3e205856d079a19f2786c67d02123c12785c5e5048208fc33e8f098992132c0164f078abe36ba782c5e50bc602647234dc59b1e0ef46b747bb890212e223ec6bd0c2a11f43748dc50f753c0e07284831dfd3c0623f83cb08113bfe04980c49dfb0124026829c9df7) (ReplayFast.packedGroup 6 0xa0c322822507f617ac048876b009e3ff45bd84f7035606cc33283210c3e12b42fe84390aaa125c24d82830c8a089421483fb0bd610042de86690526089c2d3827f074a0de437e8311064e050417c8351153a1a04367881b102a1f146f786b90cae1a8c1988adc953b2cbc5818b711bf21a8c34290208cd3013c21c8ffd06820c8433486990dda3c2c78744018c3e12b421c8555093617f41fd85eb0122125c14186450852089420085b5201e0f9c2338a9d200140867bc86b8a0030a4c80083a4a037296c1b18b28a0031bf428f480f8d061a7435c880f100e1f946e385751d4716fc71f4df59bea200a412c2bf1bb11d963b283be8d6b195c19842838c3e12b421c85550936125c1fd85fd0c7608840718fff0d6a17ac11982831c4e1bb42cf90008d6b187c25684390aaa3a8c24d4555895a187c2fe85550c8a088437883fb08720c9c03782830d861bfa2aac4390bfa12b430f82250aaa126421486b5095a10e430f855509321bc420085b510493fee07981249ff3050417383289c1b020c05c48258872187c2fe83fb0dfe1b0c2f584ad093210a411283e708d6022c54e8327074a01bc1188824953b385c193806f1c0115560c886f107f617f421c861f1c190fee21c84ad0c3e15ac2b486770cd60fec11285bd0852126424b81910aa90fee33586710ad615bc33184ad0bfa10e47fe861f0c8a0fec7fd804901c60a2c0c880bf0316125c5bd8a9d1ff1406630b822d0dc53fee30f84ad0bfa19141fd856b044219ac21c8ffb09310fee21c901907f6406a80fc41f19390fee80c83fb044210e424d86f10ade15a480386ff0cf2198c19083a7064e0da480ec14105f1406e2b4856d08d610941f343fb8cd619c42b584390922038c14583fb01862e0c043846aa03310e424c849705161bc41d4427f895a17f421c861f04fe126424b86f10322406433b866b0aaa191414583a88aab1bc4112876b09f2155280cc4ad0872187c13f8499092e064437885fd1c1b38340c886f10bd60a4c1d450138eb61c42808c07700f20c9a35ac6b50b79402e0389010953b17f4256861f0dda0c8454590010c892a2e5c1804f044a10a42de8699151509fe027858d087217f4256861f201619142d38225085216f42b486b50936404c36286fd0dda17ac190869904fe2e0c545cf0f05be162a13fc76b01220a4c1908699044e02c402783ed08723ff41bc84f716f619ec11f81ab04661a7c188832702820be41a8901715161ae43428a6904fe2a9a545c80f10121fb43c685910c262a2c6fc8a9ca02f1a7c34086b9101e20243f687070b2216fc366476b827e0c9a13fc613054e09fc3b583bea02712b430f85fd201619142c68429044a19a42de4f399e721b3a5bdcf0909ed19a621c86b5093615a40278ffd06420c9c34c806f027e05045bd83ff0cd219bc33d84f68cd3404c334866d0bd602441498dcb074a061411f9015821200b2809c4f70ce617ac1498f0b07492dee19086991706102c235858b004a073c70046b58ad210e437886ff0d861a542f5832120262e0c35a858b05be2dea809c54b09ca0d041d3500b8442402c808c06f064d402e31d858d0bfa12b430f900b2003088421c86c50de21bb424d828b1ffe0fec5c1846b04aa021c2f580c31ff73fec6f6c077064d2e0e2128dec87f7088402784391ffa0ffc1fd807b027e13dc332867b0cee2e0c800900f87ce11aa352c6a51cca3ccc806c7c51051402e110858d087217f4256861f0dfe1b0c19083270d2e01dc0a082830ade15a433c866b1ff63fe41d382af06d2074c17c42838bd60a0c1d28e17056d40260d381bca00f096c0e9500597b60b5c60f500386a60d7c4ac500189ca17ac24d82551ffd2e0e02785690b0a13942f5867d0356126c0488f0896f71b0c0278f0f1bda1b542334b7797062ddc5bd4fff8516038c15b4ffd807e00e42354ff98442013c21c83a507521b1c7fc8ffb0bd6390c1a08339068a0adc78780671f4d3fee2b686770816152c24d818b09ed3fe6110804f00da01cc03b8425056e0c7c2358e17046a0d9c16180a304b6391c17c80f906993fde1618ff5869a3dcc1a44ff3846a3f34333834c9fe30b2c1a64fef854a0a727f6c10d1fd71cbc39c4fe98c4a17aa7f3c08902ad3f9604781569fc7038405747658eca1e6a7f0c20b1d093f7e34086ce9e431a2c7904fdd86920d2c33785e10ded3f6e2f78fb09fb31c843994fd784760d3a7eac3cd09993f4e34e86e49fa305141a64fcf820e133401281569c9f0e747274fcd8c120dac36d4fcb8caa17242884fc986260aec1844fc7905a207c37386e50b7e193436543978fba1c2471a882d072d3f1631286b3080a1672348c1bb0d2215da7e1c2bb0ffd3f062e88336872f0e5c37386e50b96195c19b4fbf8c2e1b9a7c5c6970db53e267c48f8b0db5203634f87fe87270e4c116880c9f7b17143664fbb846209b27dcc231053d3ede11885ea9f6b12fc2894fb38c560e7437d4fb187ae15e27d7c1cf05f13eb619e867c9f5739a42f54f258d323c927d4c6cb1c721b927d3cf0b06993e962b586b30cf93d863128f609f471a642c145cd8b9a14427d0c6810d95375e6eb870c9f3f04f40994f9d839e16127cdc6b30b3d3e6616183489c0b18647024e8d84820d2a1c7c38f057e051c19b85d11d193e5e05a861904fd3e563408f169f27))) (q (ReplayFast.packedGroup 6 0x42f62af855b193542ee2af8bd6a17301dc03c83289d6f049c75b850ea16f03e408e50b581aa02040b1809d0e3b1c740d250b386322af2858c42b1c652f1e2b4856b044a16f403b832896bf15a42b78bc6925f2d7c49790af8ad215ac852c9f50b5227ca497c92f216133ee36b8ca2993f134c4ea47799bde1de2497cb5f06da17742f185690ad6182467d85bd00ee10bc2168329125e1b5c323825f08d6327c8528ac4993f327c6468449176542a662b8c5308922e82497c6630db218ec4974cfb99f6428e11190a299f71b5c67d50a1931a16a44c54b5fa1420db45af807700f210bc19490a896bf14241b690a116be42bc85886b706da177430482b50c861b5c1908c5aa163328c36b8caca15f428431c8cfaa15b16a44eb4b5f8ad615a42de850516be1b5c8538329027e42ac5ae8cac96bf14142b585690b7a328c35b8c5b16ba0ca409f90aa96bb15a42b58b5f0b522d72855c66b0cee15ac2b684f909ee121420450a9a1521b5c85350a999461adc62d50a7995a1adc63150a5863a318a05dc0bb0935428e112892ea14337cc36b909f8abe32627eac5690ade087c0ea4f9d89a63232770c48915b938ce2b4856d07cd389e13b87109c471e341984e0f8d560e0c77681e31c65210e41f884300f520ee41c883b00f537ce2af8c9e99f70ad4112891a99f3115c678c42b07c933b615a82250c851f3601d87cc99d7321c60d85731945336e0a0811e9987303c2b98c52925f316c1de8c40924703a425c490f8e321c122a2c66b0bba178c33b856b00960124027892f09fa127c4918545121d2f1e10e81d4924f1b7c5a38e229237318c1de8c46919f324c2708bee8f9b03e40448e468a8b151477047158dfa39fa2cdc6950db9166634c8f9c8afb10a42cc40538086014c66744f18e2a143a1fec5d50bb60a7a088c7a70f99014e278804719da0ff40298ceb125a1a642be892719f5014e5e38cc3008e33b42cd84ed19f2135c278804519ba134c02988cf0ab6246c2b882fb19b60b548238ce280a7134c003800500a60b3c34b81110e661ea41ec84450a4a33da5e3c3fd008e33b4278804519ba37cc176869919c61adc67d859984321662496c3c507cd0ff60238ced0b3613b467c84d709e2011466e83fd0852109c2128dff19f633c46758cdb0ab215cc48d84d3198637cc34c892c9237001c029850f07ba1ea43e6459b808a33740238ced1c1e33ec2cd807700f21adc1938ce28b37011c676804519ba383c67d891b026e04fc2cd491b89e200a407b8cc3124e1a641f38ceb09a6246c35b857319c60bac66d4927808a3374823859b8d6e338a278c04519ba011c6768bc7178a389c27489270b3641447ea867c89d313a4278867c9c4f011466e909f0362389c3b58ce29c4f0ef41d98cdf1c4e33a284fc215042e337c1de8ce2924f011466e804719da2e0c6758dff1c1e336c2c48cfb0ae6246c2808926a13b085c0fb509b81ee04f409b50998352074284bc0e71c014256164823f068d3d2e2d28f4b0b39424e07380eb08d518ce31b86330bd52d2e25f853f1695424621c84ad1ec1414e8298806902f1bf440b508f8312155a846c5fb0c970da47c546498c961754324508b871a3ea2718c6cb1c623a3a844c6290a9e39b2843c13f02711efe3df8814a10b101435984f29db71a9c76d508392ea14244b95081828e34ea83fc3d30ae941f671a882f1c7d41ee37e86daa0f30e1c71f507784360ada83ac4450a3941ce71f85cb066141c63be87ff09a20b6a76bc31d1dad3e4622584a10c81205e30e88168fcf155415d8f908f731f943ec444d889a1ee43f3506f843e0762836c42d07d541ae21683e4a0d33a3c384881f0da1419e18c837b1daa3b0676083bea0cb08ac19850638d0a25ca830c38712e1417e1128326a0bb19bc179505b858637a41798141023141660e7860504d1415e6e38e3ea0ab09c413681c9046e00b2829cdc70dc13e763028f9ca0a3040c080867ca09f021c0708e0101522b740618471887218b48184239847207c4313829a88d311c42ec846888cb119422a85ea8ea703743a984a6a09b0b2411f834ca097163c0f3504981ba1d3c3de81a5094e05842398adca08f04fc10b83249c2b0f9c1f186031c29411639b8719024a07940b082730185410e01880d90e09410606a8031008603bc81fc70f0e5e043a81ec5db0bd211b281dc6990b1540e63d28740a06f188c37d47118e221dde3bb82ac95bf0e2c1be838315bd40d6214840ca06718ac1d086f8a063182c7db47358f2e1cd2817c4170e2540b62ec85e904d140ae30486970db9118622984610bd540a6104803500863a12813c0ef09c204a2082c1050cf94096077810ea047084c0f95021821a002404e500f81f20462800c0f1021d3ff604480a89fd302540ab4b7b80fe02e404f8b2f9d4e1c9a581c0f3029e049c39d874695bb021c07080c48ca7194c32c8a9d9c7e2a2e6ed83308ddb086c0ea46699cd23fa22c6c21d03a5155615d831305b112a60b58e0d01e61ca439d812683d3069c0e081e90ae216342de4401883e157c06e84a887f716041f5427f8c3e12b421c8555093609fc36386c505070e9406083a684ff187c25684390aaa126c2fe83fb0bd60a4c24b82830c8a089421484010b7a19a4376827f15160c82376c6ed074909fe30f84ad0bfa10e42aa84970936) (q (ReplayFast.packedGroup 6 0x372a89cc56d0ad619dc33584f31bcb109c20442a1a1d603cc6f242998542178414c459b8c02166a89bc5db0db944d60448e00a2672dac2da8b6c901708b440550dd81de4372898cea7221144be2fc8586a25b3a143a881078ab60692082c107020944ae03f80cf013d44a612b85eaa20b0f0c882512788c202a2892c03708323a1238ec71d013d43b604190eca243020401880dd02c6010c382870f22421cdc3a18ea7024a049c0a7814d21be027c2608ed50f2a3a72770c18d1dc1448e2138487080d1ef63de84aaa2334464086512181ba1574021816f223f3a143a881a48b5b03a42d6427189120394062426784ce176c138511da0720fda6f2cde50249446e0b1812683eb165431081f4a2330b3c19051178b0216f288ac5f90b05444e0108e0087cf10b41f351118852102a887c463015144361e2842507c5442e22d84b8a213020404f51078d621524815510588260fca881c1631d52049a86ed0dd0a89440603f80cf017143fe2fc8642826f03fc09b50fd810e0384054413581ee062c09a50fb95ba0e6c862502f8c521be240cc08910310b36023902e835b06b416642eb81fa046216fc2eb05be19f2810cea7204143e602383c31e8543de11285bc85c3046c17082ed0cf943d60b781269e5b0b9c79650f385ce3842045c08b011a17aa878c58107c911e623c8173017143be13d80b6a133084c84c50ed88ee02e2875c1771c1940fe019903e936300cc20f903e86b726c44c5835b13f90fd61e1858f07e943a60c28f3a928b25144a4853f12a5122e0708e008907120c24585eaa05718a437d480386a60df44014ec38a923b0a249c6a9070e0c4c0ad8e3e891b0db4815428d891a124c2f54285850a0a342f550e789c2049a872c0f105aa0432755c1a51d56143a2bfc57f05f5438e01a804308463f8275ac10f1d6a143a870c1ff034e070286ecfeb021d436e0488285018d38960d28e25021d435e21284911ea11fee07587faa183020c05b50a18d2e1a540ea4c67a00a0ecc633501384d209bc07380a8a01b13845f8500984421fa2802c3b9075e3142779c08f1c8d3b368028c70895303442544bcf8abe300a5e6d0c1181e313c16b8bce925f03445df48db85a604322a2c0ef02490b465e68c8b08323272089d0131d9a307a030c2d72011007e4978113003e436202fc0e1010e030a00fc679125e044c02f825b0bca007c1a6856d0ad20b441f390db21c219e433182f30ad2313c62f8cc321420d4c4d8405f803e436c08986090cc624bc36d85e504da438446d401f925e1794304801f00be09bc10d826c80bf1824497801f00e2198c36e90db0bba3ff422f805f0436191202fc5e5056a09a200fc6090cc624bc36e81130db6179433c900d003a007c02f80611ffa117c779815d068e1bf40c4854480c3018400f86090cc624bc2f286790ad215bc13781d51263046417a4545a17a1514498500d8c1224bc08990d70cc6436c80686daa19b00f401c826e85a3436c08986090cc624bc36e85e50cf215a42b7806500e601dc03c840f21ba435c168826f03aa403c17a500d91b60ee463890af0c7e37b246dcc5f215e18fc2af8c5685a319e4331825b0f9a0bcc46d82d10772317c60782d72141236e33c866305e631c462790c121410b4633c85690cc6091412d8ffd0f9a0bcc5e4846308be43345ed8bcf17ae2f4c10482d10ae6037446d900ca1af179433c85690ade198c13682690f9a435a86ec6790bca24bc1a681130c12198c36d90dd21c2313c37e82af075e0e9462850e18cf21794497834d0c12198c36d86fd055e0ecc1dc83a518cd437e06a808101394376497811321b1436e08986090cc624bc36d863b21b3436462783bb187143661dc83bd18751bb62b4856f0dd9435e17a81d4a1ab04f407b8118a18343045e882d11791430616982d5182137b62af8c6c8227044c352c56b0ad208946f685bc8b5b117c054411382261824331892f0db61b742ee86790d4a16b4322822104b64072850c5690ad6428280ec321203a0c9a809c20b040a302a806d01303892fde01b803518292f36210841d190916b62f2863f08be09a45af82e9059e03a405480871ffa42bc0d181a10b5a2f4461d8bfb177600cc10780f10082043439687330e4a403474245ad81d23ff41dd8bcd17ee00cc85780e90152021c078810d0e5a1ccc397872503460eec0d085ad176e4036706840f08e6248a352c609125e198c36d86a50c7e4302352c92f18e2182433186db0dfa1a9264fc141201d1a9618885690ad6431c4fa89f313f20ebc35249fba01a3992089c6090cc624bc36d85e50ad615bc122826f04da08745af82e90c7e0abc16781f5022627ec5ed8c8b218e327a4fdd0d50abe42ba089c609125e179413786630db609b45af82cf0c7e0ba437e83110ad215b41e983e7081e044c86b8509215d21be2b4856d07d1044e86b90af217600cc08987330e5e16b4434c0d501ba2eaa2d6c5690ad621bc43489fb0b5a3a12437c5a90b6221bc38750d78ad231c486389f313f20ebc40750d5a19a2f5c6428bab185e107406a8045040a1c4c387871f20431cbc81050d38e5e044a868c141064d433e23183e8a19b00cc01b8bd2a1970ba45af50c984420c9a863c55f1939431604380c6a18738640fb4c239846310c1008c349847083c1028c22a183310c85fc3bb18e1) (ReplayFast.packedGroup 6 0x39ba406c563101913560e7903b09aa3eba412c35706f620927c3c3831f0d489631083a8a44716d42cc4d2b877a34aa052c4390c3e17f424b8ef5125a0294235522186c22642052c0a3014a030a90fc68b232e1c2440f86cb077617147cb450b8a16447a90ed10d0b05486e18c917b077e169c15286448da70d5c35d837b057e1ab43695219870623e290bc34f06960b0c1bb5215a402358a1edc57307b5484e2108712a4230b0c8d6520f8a763b8a906ce931eb91dd615687750e791f4630c87d0a4170c4c16d4b03902a37341ab8b029b9b37bc3e983571b9948262f4826a8ec307943b0873c960720546f7881b0f0a0c6435182bf23f237e42808309045e058c58148258d462092903c745029948162a08ee2a4071a8c15d9070a4030ecc6b8490fa39205a46e742c186120c341608045121e079a8ffceaf03491c7604080d50e393fb6078810c95373fb40924a9195222a547e28a9aa3fb051c8e643e18d320f828fdced51ef245ea8fcc37b066547de381873ca3eb0c6435182bf06f63b543c787930f0a1c241848501220647228f9cc5920e147ae34291eaa3e3008408c44d587a6042c26a4d2f820a0572680cd2f216e34028f7d1df239147b62d3917aa3d7158c34f91b48c0b0b1430251e98c461abc2cf51e7844e1f428efc6c10fae1f743ff8e350b9e0cda838c68520e1465e25f84370a2d18161199196878f15a43028f7f078e477a8f2c03d0072099a8f1c79b077d0f8e81d83e30b0947861aa896aa3bf3dfc2cc83e3885a0f8a8eec43908d9057e082815e9f5f1a647d74fc38d463f0a8edc6b31d89476603a806f056d475e80582b69f2f3e5c8e68e550ed947562fb87d0a3a7088415b51d1839209ba8e7c23505860d9c1a64f6986ce3da28e6c4bf0a8210dc28c4ddf8d32377a7ebc39d1fad472e3c183088af31a3c1eb8579239312fc21a8516a027022c05447818f02201a3dcd013011209ba2bcc7b90af10f1e1e385eaa26f44dc1a64ddf8c06160c6ef8584a38f072c0164e51804a39428e2c3c707c5470e1cd91a0a38326441af896ca37f016c3da84a68b1316142c48425078a180c1f14403809e100c0164e9183b63a4279ec5e10bca17a479e51bd9a02134c6ca51bb863a0c6455f51b9897e145a8dbc04b0092066a1e7c3cf099946d635f84bf0ff946ce19382f69bbf072c6ef51b1855e38ea8d7c5fd0c3e10e477a8497091624b423551ad84760e6c1a751ab871a150c3724f45887217f477a848b08d93b6e76d84c10a7a3d1441351a9811202b28d3c35512bd24c6161893101f237a42c682f492630b0c82d81d300ea087449851a5812e055a8d1c5ff0c8d1e1e183827d0ee21e1a82ec65f20b93d961198f6496372c6c1c0837b15e52c6e58d838715ad468611d8e20a33f421c09c813d05e946763548dc71bde38fc2e58df88aef17b43448576a3371a74340879b0f321c1c6e38ea30d9945ee351917aa33300f4035803b00d20c9c1784f85886a3e147b6517da03a0bca1e6c02b079a45f28cbc1c9036946562ff9193846a09a28c2d06520993b5e35991848ef30d4c0dd83590ef23b5a77dc35f054e08a477d519186be257a8c7c357045a3ba47498df8a31b16a4776518b86ae1b3440a8def07021aa46fc85cb1ea945d640a85cb22e9462611885ff0bd5461e2148406a30b0e943138283080a42142d2849f099607c473450658046009c0ab4f559eaa38fa1acc2bd06b241928c1c3150d461ae20f4c1ff03d119a62b586689f4f1b1c7d343238d7a0c8a87cc41121f10b860a082e0a0d314ac8344f0b8d8e3c2a787c04f1e1d41f6354907ca2f30d4c8bc42a182ee0a82881c0f32205448607991209f3f03dc7cf46538b8e194a8bfc2bf22fd45f6311917ca1db034c876447981a611e21fac41d07e907d610c81f480c307fc0304ced8bfe33b2633c31118cd2dee0678b7aa09708148254f338d3e3cca8b3c6af22cd445e10f9116a1b7122486d50fb81c243ea09ac13d026943c621690f09fe70dac7f950078436401a3fcc6b10ff11fde10a87f68fc318743f0448b810e122a029c04100a524b6212892ca18b038486250378d5e40da7bfc6991efd3d462128f509e03109c7804e2b835238aa714c4251c51386e01e8e1aa30318b406082a2a0fb0e4483e8822a2ff08ac1c88330a2fb1abc7a543238ac60c8c732514b858e452a8bdc3190d713b5e3438ed6a2f30df476088029f770abc7dd51779c6a208436751759bde0cc21f0c5b907c13e2e1b68f8aa2e71a5c37e8fcca2e344342ce516f8a7e14528b6c2bf15d945ae28a8deb0dd145a62df85c51539459e2a69036a2cb41341a6823b03e50bb63fe8783060d0bae0a0811f05da0baa8b1c0e9015d458621384850819445e2169116a2bf05fc78e411189ba15648af81110a1d457e26e847507e5436e0c68f129f4707447d181d29e23038c06390db1e2145762a584f4a2b7039424481871e390fee21683faa2b317fc32247a3806e1e8c389800707b1455e0739134a2ab17842f4849ea2a703a422f8ffca2a30594860514f81ca031a3fdc2230ff5453604b80950bd5110e04b8442a2970b1401650238352408a8a4c489228f039425c51458c3e10e48a1c5fd0bd5112e2f98435089545063588ec89eeb1b1c7ba513f8c560e8437b506786aa419a89ec5fd08723bd489dc28501c6)))) (q (q (ReplayFast.packedGroup 6 0x1af434e899f070e142c4c4879d18c631846c99203067220a43ef8e3f0c1a17ac21c8541073647aa3cec99f0a8e0c848598ff515b6487c34e83870a16262415d836b0d7a02d436b91f310521f7c71f8e650a4e18547a28b4d168e2d5435992228a17487c4cf83870d3a1af456d8ff50c0e1b0c2a390b3064202d43428c4f189a204c15d92030f3a20a41df8e3f01b6185c30a8aa5097e46ac3f382ed006a07fc022850a954b2ab45a6843923bd204e6c38c4f0d862b345938a7f0c2e204c71f8a4d104e08d472a9145154a2b1a593cc4f04760e6c8a28a390aae3632591cd930dae364256dcff50a8e42cc1908685243e1a7456d8387232e173c15d8b23249a194c59386b3244631843255223857648141c3869d0d7a1b5c32591f30b8e20a471f5205870e3134325519795822b3415f84bf0cb92b6e2a38abd0b9e2b6a8c4cabd06c22bf27fac547064242cc05a86ff0a3e367a7a0c36313ed2a9629f8ee290132a948f5853f1e8238fa2a3d1891012267c90f83870d3a1a144f585472106185c71f882b1052209c3b887c51caa45ec2808ff50b4e27844b282a7045209f40ed81e323b627d27fac6c7046a007c8e79145028a465c4e54547a31227ac05a880906d2487c16191c312963fd40a28546a31302d437f921f133e0e1c34e88090d8e1a1428f920513d627dc6538b4b1ec6272c2a1894b0736420c30b918912ca08d48a24809901226ba4f9c7ff1caa1732404d21f133e494c15f83810d3a1a144f584bf0ca627d4359865d247a192c2b0922313e5192e25f83190d3a1af434291b505da20240ed864b22f5197635e865ca49f45a48c5521f816a27e26e6c6851b993bee34e8989063a3bea902c6ff2409483e0608ef4a3fb185c71f4b1d9596173c58e51eb8c2e47f282bc9af0b9e26227dad0571029151e34e85430a8e46aa77dd08312ca2d5e1af88128ecb2ab45668b8514e20c741af8efb054e1d922e7c3810d3a1af418e82bd06a6173c8388a238f1e288a32ec5cf0cba1ffc71a8a23905241ca329ce6523d6209a2e7c5cf0ca5151e6f58fb48a83288c2a085470a862d322a0cb8b0a822d5a902c51f1b71065e0cd8197011e031a8fec615154928e65668ad50a7e2b1a517ca2f15a60d7c53c4a2f86c20d8c5264a23947228bc29f8a22a3bf188473d51cd9b52134c68251898bea0d8c7aa4f978c424622772c4f709ea13242044e5d86ae0d5453c415fa29a057a4bacad31f862bf2412ca0d1f8628523b7d071103502d605a88251dc9192e2d38ec4816b494c4ba88250bfa3b0c8a086b106f2477c4f5864b0ede27dc4d789cb097e1afc34280b5239a1f5c85983211312267c6308fc2816b42cc0a28ff3210626244cf896505761a8c05a476f9cba26ba325c9f70c9626ba05ac619016a08a4153878b1f2e1dbc3c281630611477e412914106f23b0c34289eb133e272c25f81470d460afc8ef91fc92eb20944ba8ee59dca494a840c3212166367a772c7f9129525d692988250bfa3b944ba836113113b96412914106f23b0c77286c90a3e17f44f5897506c60eec4b289af139636048e782af028a487c8414ee58d92147c0b0832b02b242044f54b039b6633940be8d1692eb45041bc8ec30c3a1a14367881b102a20843e287d30e16493c18c917b1dca0efa412c6fd104a27da052c4ad0149209692988250c3a25d4581894a92eb25d44f588250bfa1874342898906c21b3c40d88151042483c3e287d30e16420c9028389139612b490d899e92eb25d4929c50113c1492619f85ea92eb209430e8975160749444d74975929627ac92488150fa6481458186fd0a3e25d44e58f45895a3d12924c7f112ea2592907c6b1102a1f4c9028b031f6626ba581c5491395209634292491606494c4a583570d0a39e492d84bf0d9e209440a87d3241d496e3428b75097a1b4c57b52538d0a494c924d25b097e492292dc357155a2bdc92cc22d22ee37e2929d1cb24a5495e2da8644a4ab1a145ba8dcd15e9494e3428a2f142a373625f882496070d5c34286cf06fe20545818dcd15ed4946358854d1cd9493e57b920515cd49362808b1ca3bb17f425691dca41f2bd49078ae69cf318742a784ad1cf1492e7ae86cb0be629828fac3631f0d424683382ab23e925d637e868513ee27ac25f924b0dfa27dc4f5924d137e219443085ff0d8a0b0c1b38f69239e48ec4cf86f1073e05144ba9185212227cc2b486990ddd42467b6881d102a1fb43e9918d0a02465c4fa89e12122272a926c4bf0d0a17cc36588150fa647240a291cf249726bc924c825133d369e256843908d50cd621b814706fe150419a459d8d0a2cdc2f986cb10361f1440e87b70fca1ac418c917b0b4e16645c283d71e662e1c7e2859d169a44342198da71e060d5c11a8b22a48f10ac1f54f7b8d963db42f98b388a2f12fc72a87072392145c7bd8b3c953703bc54d4f1f9e3e049a922c3a10a9e40aa697d14d1a5d490e232826ca4830dac7bb523f8b3627ca91ec35512c948ee1ce8f2a8b3b188c2ce4fb78c12007c7db5239a3ee049a8e5c6b10c56472a91bc54d0df548d62a79036a39715348e551ef897e47ba8e3c03f007a162a1f1d1c707c548ce35884f294eb29d41af8acea1670c7485952318a563b8a917c62b23970e8437d417b82f6472a916c5090a1548ae0d4826aa4530c846c552278d6e) (q (ReplayFast.packedGroup 6 0x18947a54607870e0e2c5434323865e05ec34e85170a260c8485989eb0cb210d43ed85f71026413436f85cf0a7a14fc19182b90cde194c3038b5714722b2c5688625080a3d2a303d0b3064229fc54387d515610c8e2fb90b306421a741a682270c0e2d5c6ea88d718c22fe436a83228c0f0d341138a7f11760d7c30386d51b1d204e62c8d8b1bce0d7c1bc8dd514fd1f6e0bd869d13d619642b3851321660c84197823b069a0d2c15c866f06f20e6c3298a15140e283451a87d586be481232cc51321660c844f5817b0d3a0cbc05a868514c22b14571865906be0e1c15d8c4d1b0e46d41cd8827235628723b2c38b23f9196634e8a61158a2a8418e8b5686470d241bc869d0c2e38fc414878510561dc42fb878b1baa0c8c32c8765063212a4184476591e22bd42b28afa8c0f0d241bc8a45117a17dc55585651562183c19145cf9e461b922b3d1ab0a863c8a289c517065e02d41b485128a2f05ec36f832f016a146c37f85170ace0d9c84045678a2e0ddc4fb832f0a2e0b0c1a889bf13d612fc0bd869d0d0a17cc7a98f170a8620543e991c9028a252c8d6856714a229141c386171ea9159e78b88210e16267c18c91f52105145e4f589bf016a146c0bd86df0dfe329434e832f0d0a36c428b8a2f046a159c78b8ad3063a0c846cf451793d626fc05a851b02f61b7c37f8ca50d3a0cbc34285cf046a3da48e7856706f2051478b8517104e46ac71f8a370c2e470c55945cf816a146c0bd86df0dfe36c47a0896482f727e40bd832f016a173c1b486fd0a3a42022e7c17b06a226fc19780b50d0a146c2e78607046a0c848598c5918ba1d9430e84bf0faa47246e781450a4e1fcc1cf87db0d9e25423f9c34f0cde1bea3edc81b097e1a141cf890f10491f563eb870912ea207c78b47658d0a2e245668af71e2e480c40d460782f626fc1bb85cf865e0d9c4b2832f016a0d9c4f586850b9e05148e48709103e492c4fb45cf865e1a141a882c31fae267c18c90831f0e1e6c4fb87071e2d160e30d85828b3b1824725863b0b090f5e165866f046a1b1c15791df0c4209b4734858321f61f6c14e417b93f216740bd89bf065e1a1437e8f891c9e37dc1bc8321216631846328d8f0b9e12fc21a83d7046a18247f9814523921f643eb87e50f6e3c0c43043d7a1660c8405a861d0bf6204c6cb83d714e9173e8598321016a1d945c2860907ae18744098d968b3b1f540bd45658d663e9a1e3c5630c26078c3f9417b937e0cbc05a86850a360f1c2b2817b13d60c848598c591b1628bc1d69189046a358c3518383055e159c78b8ab28acb1bfc5c88ad506c236c20bdc0b50a360cbc34285650d7e12fc19090b31b1631646cf8d91145e4624378839f046a1a8c6ce85671e2e2b4c4ba8a3705761f5c8da817b2391159e25f86bf103620543ff87d305723f448e4456597122b341b0831d24510f1e05a851b137e0cbc3428565078e1bfc5c88db10be60d8c3658a7b102a473c3e9814523910f1e2b289bf0ace0cbc05a84350d8e1a1430e8965046a473c2ff83c7028a47243ec87090fca1edc40f8f031ef62e3a2b3cf41048a0cbc4df80b50aca0b0c91d85670a36362c80591d31ada166e15390828acf0b0c342831106322bf454385f30d96207440a87e50ed21f4c91391c915f2051434c8f25069a0bcc5288227036e0d8c153824e8acb0cbc16180b50a3626fc3428b8b171248ec2f98aad0d9620843858af7063214045ba91f514e217fc2ce45478c3a4942285c7b70fca15842f791e71e050e5e28e859a865f26bc2859057072e142c19789bf06da25942a39091133d151e3038af6872f142c19789bf0a8e10d42e783810d3a1a143ea88d911aa2af485982bf0ca647bc568814b02920e5c2e3864b0a021acc58e4397857e12fc1cb83810d3a1af43428e3f1db620a43c287ff061215942b392388f3b16d47e245838b6a45c42c146d981820a62303c2bf07021a74342822b06aa47ec83e865d0b4e183c30a84bd170e2d347e28b748a8f02d42e78513159911362f783d70bf61b0c31082af1f6e08c4218902d04da06dc04d844d1f61144e34b85fb0db10e5e0a38543072e144a197c50b07021a7436f80b50d0a146c37f8db910ca27d425f832f06a2197415f8afd11de23c45a585f31ec6399c3ce8ae70a4e3b5c57d432f8d0a02d434e86df0dfe0e0465286bd1b62151c1ab832f1c7e185c3038ab2865f12fc41488270ffe0cbc28b49f5971217cc8c58af690cb02d459e8b371b9a2b8a285c50b13f11f562fd80b50d2e1b6628e86dc8a17142c37e86d9016a18742fd89f515820c74190851d0bf62c2c79f8813164a0f5c6ca46d98a161bf436080b50d0a17ec4fa8321216627ac25f8aa51e7e1b6432f87150a4e26fc3ea8dcf18b221924dfc0b5137d2a9605a851c901b1a14406850116f927d634b8f188fab17bc1eb84350c3a17ec38a85271b9e1f643f287b70faa39ba432c7d710c32be47e18ace902741b41f5842b0c811f562d38f908f3b140492a4607855e0eec6c045479cba406a285c99f13ee26bc6e689ea816b142c2a3835f016a3fd4303899f057627e41c3869d06a21b0c4f5886110ca259425f8653046a007c4fa91450c36272c721853f086e3a64372834d104e05143ea45478a8e2622303c0b50a8e415c4fc450b9fea181c361854721660c8405a8adb243e) (ReplayFast.packedGroup 6 0x10c18748879f821462430c54b2109208e34391828eeb14d473a47738d8621822e8c3370b9617448b5460f8c123e2a117c22f06a212944a8860f06a20e4415f86a3110e288c3c284a50c9608bc0b087750ee614b474a8827105e1e343858823044e0c644bb8307077e18b406081db1fdd1dd6117860f06a20e4415f86a3110e288c3c284a50c962d3c74a8827105e1e34385833306320c2418383bf01e608040d185050eea049a0f3c1a703cd221e1178351094a27da41ac4230e251dce1a88391057e1a8c5118785094a192c1178aaf14e60c648ce862d018208c4183879903b63fbc1df460f845e0cac12283748b430c6418444d984621884157829a898f38d441787930e12130429e86e90b921462252c6a30d02243a23ec52d1d3908be263864f06a20e4415f86a314461e1432584d90b4208bc30f847d06da0c6418381db233a1e640d083bf054a418c49e80c1053a089c411907d0f2617244b187090a5a144223ec4c70d0e0ab64948982845f168426c835107220afc3518a230f0a192c307836d0632467418483070f32010c0d083bf0402036c156895d106a1dcc30a87110e4a41f4252822f016e11f2307c5a109b2131c343835107220afc3518a230f0a192c4438319233a0c2418387990086076c1df82a50402036c4c09063107a1884118860e910f0e4415f86a314461e143258a4b110e28fc444861506324674310907d060e1e6411381db077e0a9410080db0c1f0a7438880b1094a11f22d0c4d90b420db44b245a1898e1a1c4c444d986a245fc71a882f1d2a156c1a88391057e1a8c51187851252131c33f868306320c1c0ed9067054a08ac83e86150c1e183489985fb0c8a2dac5b68b41095a1682263c35107220afc3518a230f8a1e143be864b0dbe0cac26c82cf062a460c16d82d912ea0c841848307040a03bc0d3850516460dbc1d3824502c227cc09340018a1e13c43e38001098d13661a884d9112e22663518391057e197451187c50f0a192c18c919d22f60c2418387990a0a081407a83bf0342049c06d8774912f13641a886a307220afc32e8a230f8a1e1449488d506da226444b89f491ab0d443518391057e197451187c50f0a24a446c88d513eb0c648ce917b06120c1c3cc8423040a136c1df80db09e113661a8917f1c6a20bc74a855b1d2a0d443518391057e197451187c50f0a24a418c917b0612108c26c816f01ea3ada4f9c73f03cf1d8c3ad81e71e6606fa4dfc5330a5a2d645b38b3f23da3f124bac3510d460e4415f865d14461f143c2877d12520c548c182db061203bc21184db1d6924a628480b488fb0e4430a853520fa174423e490f857e0e4492748f184620a72477c5d90bbe190a46bd0fd0539189e35986270b3d0976129825d0bd5202e30b880a917b08d415b432f8bf21a641974865a2d23d522b3c4bf0acd21863168fb68d97073c7bf846304cd189671c8f6c8203040409d45c18c3618922b3c5670b82171c7da86ca904b076c183481f8efa0b62201c4030b49204e0c38fe4901b0b0c17c80f920b520261ff83d08b4317e42da85a08fb7078c3c78785060d168690e85a08b9b206c40a87ff0fa617323ebd05102751f5687e826a8c4b17e431247d1885e12e23d5c23120b11b5674a86591052171c3ff467b8d8208ac219c43323a919a63428f268acf1aec3fe87ff104e206c2b346598d7e1b8441489f3104d194e25691ae8c970e5430b822d153918962da86428c0f10dc3e845cf8d9a170c8dc45838bc209b22bcc5ff04d5159e75186ca87bf0f7c1e845179b8e37bc83945138bfe09b2285c35d045617d477544d586ba3c82226c6630ad2386c17943e39b6a1adc6c743d78d6219f21cbc31d0d3a2d5a1a5c03f007646f2197d1c707c50b8e171867c864717d48c5417b9ce247d205ac0b50d0a0cbc0bd869d0a2e0c8c1b582350c120d2c0a289bf13d610d48e487d90fae1c243f287b70f8a20b47818397070e45ec71f8e650a02169c30b83d723d62ac47e28aaa87af02d4197851706460dac1a5817b0d3a26fc4f58567028a47243ec87b70c1208d421a87e51e060e5c18c83870e1220b43eb87ab097e1a1422683d6872f0e5c57c43d786421a7435e8e3f07ae171c1cd8824889b0b0c26a91c314650f5e28e8d9086970c8c28b832f06d608d430490cd003e05ec34e86df0d7a1b1c05a91cf209a0d341a590b30cce0ae4337867b05960de428983d7097e10d42e786530a4e14f429f844d0af2185c71f882b1052142c303861b0b063d2c5a9840516ed181e3c28afb101a17be184812109ed15e645e88090cd22ac2226c2350d8e0abc8ef862107363bf4734854087af144c197851706460dac11a834b06f20d3433791cf216605ec826869d016a1a145668af707ae2ab430b8e3f10521e143e28ed30d72076c0f185a71d8a2e1a1ebc9290cce0dac11a8609219a007c22683d71709144e197851706460dac11a834b06f20d3433782b90cce05ec30480b5166e2b8c3298b3b0c96160c2b08b388647145c0bd869d065e27ac289832121660c8c4df857902f6144c77d45798ace15e41c3899e8af32c8c1cd894a8647144c859832113d6145c05a86590646051428e923f1a02362c2f7857905ae2622191c6590a2627ac0bd869d065e41343ed86070b9e0c8c29e853f149a29445368a670576194c53b84050d66))) (q (q (ReplayFast.packedGroup 6 0x19fc33283330a5a14fc2a1853d14522d045ad886115da29945b6433381361a6433f866516c614e429a8533144e0ccc5ac886115d629945b3412381360d441ab81230c4a2d8c58985392386289a312c52d13a9048e34e8699024625ca186c38707162a12091c6250ec9026e53886990d3a026c30a86250dc1026e53886990bda1a7433f8aab14e21a647b6869d14e220546e386e506f21b8430b85cb103a1da43f28929155a1a6434b867f061a048c5498aa31ed2194c2fe83630a3e026a091c69914e20c3440a87d312522ab409186670cc6198455891ad047605143869145167d2ac64948ad694e324a434e869714e21b941c38af094e32ab42fe869d0dbe1a6434b86670cc6198432f8829104e20bc3c28e550e1629c42d385a916e2186c7628a2f03b60a9410a8af1050200041c383190bd62c6418383bf16d210c432d83510a3205148b24a7190521f1434b867f14e12abe3e98f56955b2abc556869712522bc2557caad02461a7434c8667155e2ac45598ae11f0a39040a28765235a2a12559cab1155a2baa558caad0d3a3d8c4ce4aaf8d320c342f68aad0d3a19fc5578f6315b10c3634e835706192abe34e86df16363ea2556caad12521a7434c86970cfe197c1c383191fa620a441387850f8a39548bd8f330b4e2dc476281db060e196c59a8e9d16d12ab634c867f0bda1a74555c3871f512a962f88e0482472a9405a812294cb16a48bd438d887a425a186cee9102a371c1c086e482471a5c5328a2d1eb620a441387850f8a39545788697145a0e3434e86990cfe197c18c917b1e66169c5b88ec503b60c1c186865b02463f145a18e8f16d1299634e86990cfe17b45558fa9070e284a329c6630cc229943298a4095571a7434c867f0bda422a552c1a10d3a1a6434b867f154a0e1c2848a2d0bda22245134aa58a12284a550c3870fbd2a761c58fbe8eb705647fe823504d91ad637386e50b961ad2303c22d0c0d194e11d9144814b029432941e98ec61d6c0f44a8791323af43664a7f897e17b471849d78a9e397a0bdc17b1eb91a6634c892913ad29ee7e286391ec129de21785bc94eb17f44b24a71a2f62bc223ece411f8e1b94384865508f929b618e86870d71299e34e86e08bdf1a8c18c881b102a1e143e98e8f0cb617ba530c2bb0d261ff2528cdc70ec929363549078949714b428a8deb0fbd0a0610a81af050207ca522c07f016d28fe12f9156947333f42698d76946f0e145084a35876a364a517c5fd143b1bfc3214a159a8e1b5c6a24a0d887212b42334a0785861b1c11d91c3069a45340ab49fd87523882088c415022127de2fe91ad0cf23a644b2481f9bba0d940dd881f103527d6256861f1d0527ce260853b1d1d23562bb8ebd1ed9026e2f88439095a477430f88d50136378a3eac62104620abc3ea49e796fe437a46bc62104620abc46b826c937f0d544b649878002260649489dc8fab1f5414e497586ae25d24bbd20d1da925d63c687071f7a37e2226c6790899259636391de87b710741ed495d86ae478246cc5f911b11a3e3478fda92a31a2c78b489d8bfa369a44cc68f1cdd1a462f886908ddf1b1c377483d83461c42405c5fd0c851f6e15f87db1dbd1efe32f87148f57122c5c18da68f3b12b424b4589a04616223c0c1af03f5180630091c68dab16d42c3465d80de12e2306c0c11be117462fd86210d86007c24682af04620db492145999eda1efc8c644c5845a0cc2252c3571409000649484a507221a8c0008e3f0c2a18347328e95057e0c642cc8b6d16c614f45ad879d0d6610147e28b6b0b4a169c34181db098a45ea2ccc6a30a5a14cc5b38b590f3a1acc2028b650b4a1a0c0ed89bf098b1e0418344a580023a541c886a31c7e1854199438f8a5a2722199cb3f0a5a2d02184cb6f0a5a2da216cc2af22b1000649488270f1a3b54000895e845f136c75b4001894a08bc30480010cfe1a0c34286870db6260c4eb882b0fda16642d385b50c7627643d58eed20c5000649488290f8a45ec2d380010b321e141c882bf0d460c6418381db13aa45ec2d383190a0a275c4e88f3323b62762000c245000107865b1850516b105261a982d880030afc351839110521e1418c8309000207844c48951029107861c888270f1a0afc35188290f0a0c6418487c522f6169c18381db061e3954360852d11320e3c28286d50ba20d4c4c284c3098a052c41e91db024e07844c6400190521f148bd8423057e1a8c1c8878506320c241838205061e20bc38588270f1a202c19983bf1132197407980db09b60002405c353130d129640583570949202e15f86a3072220a43c2830f105e1c2c413878d0f8a0c6476a83071016478444e8a690c960efc342820101b645ec2118710901720a43e2878507220afc3518319060e076c405831913fa276c3418f330a0245ec50089e70b4e476a405c80b10521f142cc85a722f61a144ed4887846607ca405c22f0dbe0c8418c87cf0dfe363a3e7c353131d0e4e1e283e483cf1e3472a88868293209c3c688290f8a1e143be83910d460afc18a868706b2460c18483070846081428787cf0f8e1f2439b872f204a0b740f3880b07260524093495187221a8c15f868706a6136c32e412396c2048c51644338c2a10ca46cc61b24ad07860f091f691ab191423385a720fd225e30f8faa911314b47d4430f808a) (ReplayFast.packedGroup 6 0x75c5718a80894b0c64252897906d21a942ee85690bae31444c8891b18be190c3208abd2162330c4c38b2c923726441b4887b074a1a942ee85e30bca246c5dc829d0c7a2bac62b84290932315423b8987161d246e145891a93231b5c3528c5a92f315a400f86a50ade075c18c8c0f12f226424dfc18b021125e600f8569158d21ee2b5856f043207da252c4a50d4a0c6462744a5894a21ec00f91c090f74884502461397c62fc42c78be8894b21ec33c86130bca25e41a684a50d921622252c6790bca184c4bc834d0cc61a9417984a51662007c57490d892f325e457e84a5937e007c2524afd8d4a19e425785e515fa2a7c1a38af307512bf63528679095e198c17a80f91c8e023c2b582f31bfe17742f2829d15d2007c50249798d4a19e433182f50f9a0d8c4bc89fb12d9184e1398613074a1a9418c8c508c2715ac57e861295c70c4c0dd8c0e8c2715ac2b7827303f61a9461283130cf21794586834d06a215a450189ff1322184c1b3836912da281475f8ae30ed92c362b5856f04e607ec3528b0d184a30a419d83b9184d2c362b58afd83c6280a352d0111c661a9257dc9a7130e26da57cc423203d2bd62b4856d19f12bbe2b5856f21392b062ee85e30bae12dc84986449553320c2b98c16954b15cc2698bc88d4b1a942b4856b15491a963528af894d72bcc8d646a58d4a088462190bf0d4a085c61a82211886087460f8c8b0bba17942b58afb15ea2f6c2698a6b15de09245608aa895f71a94656801f0dfd2be63528af90dfe32b257cc6a5195a19e42b4856f0cc6007c0e98cfb20392bde67d8c7095eb0b9c66d4af382a2054c7234af183120d32577cb7303c62bca505ca8d070a282a462c5e50cf215bc2b688c3151a23141bd8a9f1c8a0d3a576c5dd0bae190c323891b155708945554aeb84461b8a574c5690ade2aca573cc191736112460a4ae5863a45e2571c7071dd12b865d18c69089231b256dcf9d17b92b665d88bf1216a302256bc06b00ce0ada56ac07300e21b8a569cc39181e09245d04ad1984a163c62a43e588b60f92567cc0b0ae630aa566c5a7143b175c2ee8a1c95973b647744ac792da06ec4ff4ac5991e320c2248ba895832ec4245829c957b15a42b782591567086c0e949e7974e2ffc06a89e6950f17b406a87131d0a028438f8733150e0274004810e956311cc0644aad81fe3bca555c42f0dc52a964ff85a914052a8e2ed85e10c852a4e2af8dbc951702d448a4a8586ca210a528ca51100d1456297851494cf18545334a718c3e176424086408f1708a43c54a2b8d520e1c7694a23870e399250fc5a9202d286605480af0bfe022a509c3bb076a3692176c2bb0d260c4c1764951872a1ba630b864c8b970c846c944c781863cec746433782ca339a0f3c53d0982131c0f38337104e172c37448b78efa288a459c4270815127e35587da8883110405f849e90fb0df46b946e38ad615a42de468f92a23af434746518d12462a326c6e30c9a1944545464d9c7e193437146b58e1220b43ee8e3507021ad2432c5a50b3e0f2c8c348618136408c0f9821705e520f610f81d285930b2411f834e8f3b0bcc10b901c8d33345c0b58ce4878f08a415383c68d2f1bf4819467f886e45ba32ac11d216e3fc2303c367239e0b0c7d78c9f1e4917be044802c8b473dc428a45918cb619543278357070245a443291750d99162625289b6895f026c01e803b05ed02ee25780ba861f2d1c5bc42eb813601ac01e803b00d246ca117c09b05e60bac17c42278b6a168c2c4859e83c310e43ce4147846a0d9c701409b92521a5c34c822f03c23db440d87c5028e29c404d867f0cca197c1138ad722f616a42828b17162221848b3854d161a0de429585ee844f1a5c34c822f03c2051c2f68665044e195434f86a30d422ba4577835710c241a45724227845e141434b86991eda206c3e2881d0fda051c04d867f0cca089c2d4917b15d2472c2a68a8524660fb42c842278d2e1a6411781e11eda208438588151bde206c3c2881d028e17b435d809b0ac219fc332822715d22bbc8e58861150a181c5724227857e0d5c8c7837b063237e441e83bf060e089c31583a11d2108be0a381610d2e1aec53886990ac219fc58a83571dd2206c40a87850f8a37bc57686a3057e0dec8bd85a123f21ffc2d780f3045d051e0f086990d2e17b4538867f061e2c54514814706ae0dfc8b68f4e861f078434c869714e219fc7b6881b0f8a068450c8505144a0c3c8bd8a12861f3db440e85ed0d7615842d385a914563f1450f8607061e284a0f0caeb14e22c4c34b8699231e21f434b8b63013619fc41e91cb03c120f615f86a3116622dc1ab837b12ee25d418c87830f360c1c28683bf040220f243ec69716c61a642f6867f10fa463c187487d94e226a2187c2bf0d460d5c1bd897712ea0c647a787830f360efc183850d061e2a4c06d820110fa1c42549c37f0d460afc0b185a094e31a5c04d86990cbe274c30e8f6d102a1f4c532908924a2271c4f989d094cb27540d089468d2f1a5c4ed409b9252026c4ee45918c261642513c561154927ee2ff8fba913306ac121470d88a21902091c12311311986320864301d612e2329c5e908cd14de6bb85731a810cce29b8b5086130e1c4fd917a82473af44a8409b9252026c34b830906661a640918ee88667206c3e2809b0d32)) (q (ReplayFast.packedGroup 6 0x305416a884086e7042c33c856b0cc637fc17b42078102035c04e40b38022314c1de86a48023004475380b3118a30f406d89e70b1a1d5c39783b5077631e4634833b07f244d47048245003e30541b982cf040e003c08643f98b1a231461e83bb18d20ed463c833b01b600443978ea70bca175c5d383f9013a408400482cf110609ac1b74a1788e60fca4f3c0e901ca2e9c5de83f900fe02724dfc06902fe04ca470c28b21d1231646280b28d4b231461e40b7808a02da2c6cbff01e200443979118816f2bbc61540b380221d5c08580330cee19e42b7856d15de30ac022817d016e30f410083b518f216341398277177a012435280b300720384043802d137e030a059c6a515de30ac05b8c3d040201140598033174e0fe44f346a5816e30f45778c2b00660114008875702fa080464283b518f2163413b8bbd04e6061479484730801163605987130e52178c2eb8711077609141fc8c8d18d22e9c2458bbd22a22ffc8d4833b08ce1b5c1ba43f98ad215bc12282490b1a305205bc3f9177a02dc5d3807f00221d5c5778c2b02fa01140598c851d4e00cc3528c15225607fc389874f0e52285c0b888e118f1285e05c84a3034923860b08a1702ca2f9c79b8bfe816f0fe45de822100221d5c5778c2b02fa011405980330ad215bc80380e7182a07fc470825f147e0adc5ff8273010605943898729016d23862b78569200e30545778c2b00221d5c3978c6905ae0184122909701123fb45ff43f980221d5c5778c2b02fa1cbc02483f9182a238401c80871c8e03b44518c6914130b5c08648e195de30ac008875702fa0fe405985e30bae11ac470801f0a46321a470cc1503fe038c11082b71ffe09cc63c8a09060628745f343f9844200442b4856f16be074c80382cf048a40845d3417d990a15a42b780df01a6036461e8bbd174e228c80388e118d2305412280608167103c51b401195de1ce40198c2b008a28f450d817d0e1e004406e8c84802300446158a3d17ce286c01980450e7205f438780ef14a609cc06687390f5e109c2178c831916439c270858f02c202cc1fc8ab1177900466158a3d143600cc022873902fa1c3c06e8c850e7228f40be8be718561d7c3d78a53084e10bc6418c8b09c2412c2c7801107ed294e6158a3d17ce286c01980450e7205f438780ef0cd619e4338856b0cc642ac7878c83204e439c1818c79142e036c61e417d97ce15ac2b6840f146e2aac6458417190610242058485090e135c6448bbd02fa200251bc5690ad628da51eca3d143a30f251ec0db185608046158045006615a42b5870f081e108c87b8c8a946f43dc1684a1d827e432250dc201040a30f447d8c8a942f05ac5de80e3051643a40b18bfe94230114102870e9417002c04e4a09808a30545fb81a71e61246e2d48c8a8ddb19e43318abd05ea1bb247dc63b191923860439096918b18fc64648a3810e029a441d0cb16be2f4c167810c8d4b2ba4122809c894b080c18081e4889b0e1c54143b181a2036c5db43aba00a319c627438987560e2443d8ac714390e2625283790bba179445188c514160a8c470844d07121a9433c83850762220c508834f06262ab45f28303184923862ee85e50092013415148c5894a0e24462844d07561a941bd8ac316620d841898373189d231645184a506f2231422683ab0bca19e41a38a6b0fc60dda451c38907061292226c389094a0e0c22684a506f22314505444d894a0de42ee85e50ad611346ff829b055e2ba2226c6a5075612941bc85dd0bca1134157829b10f62b3457e444d8d4a19e433182f705e60eac25283790bba1794226804d158e0a7c4c8834f06e9113635286790cc60bdc17983ab094a0de42ee85e505360a8c0248b0487630e141bd8a1a87570eac1c484a5089a0bf41d88c37158e311a226c3ab0d4a318a1d5c01f071212941bc86a50cf215a42b583ab089a228c257836913662cb452f83850706286c54f8af711c22af454048e18bca15ac4708ac70c76460462f8ad11c52330a470c5dd0bca2adc14f48a3803e228c1c484a50706246a451c3ab071212943528679114623845618a6b146d228e2b7801f0ad2075c1d588fb0bca19e42528379069e0e243528385142e2b8c4518a0911422bca50bc569126a29ac51e48fb87121a942b48b2d15c6297a226c389094a0de435285e50cf215a42b78347165a297c1c18a9f089a075c5718ac2889b17742f286790cc611341798ae905350eae252837b07130eac58384a506f217742f28a17158e0e2454682a311f61a941578a5315d20d8c569856916021a9433c866305e62afa569cae90cf2198c5698679160b264440283748757285c35283ab0c76318c57bc3b309490eae58284a50d4a317c1d58af719592c162b58b050ad216a45804a178ad62c142b48b01094a1a9450b85a915fb317c1d88c42942f12941bc85dd0bca21ec14d8a8d071323e447d84a506f2179433c8adf07120d3c5798a16894b12944d34abf9d9e2afa569c2f706ed129625286a50632318a563c56b0ade08540fb4a6b94d601342ee85e50736372453544a5894a1bfa55bc48b15a529ae33c8a6a91c312bc4704a818bca177477e86770cf215ac2b7856d1bfe0bbc14e829b074e02f40c58185202929262ee85d70c85264601d856f0ada023c07c802c92f31a34366491b949215a455b86a50ade) (ReplayFast.packedGroup 6 0x7f42f286790ad615bc3fb87e91e6e044c172834d17ea0e8c0b2828b17690fa6200800900aa07f42c6800f07ca2bd42f285690bae15bc8638bdb07d22d7c0e982cf05ca091463884a7176209b4810874d034a0ebc640876b17e22b640b58bc30dc7038c47044a78b1a0024204c3e90ad215bc8038aef18451006004858d21960fa65778112859b058479a4009801e0f9457a87530dc6163400783e515ea2be4200886f094e15a42b6840900661c3c02d8ea70e5e1e941f4800f07ca2bd4200855f191e42f401f866b0cee11142318bab059a027c8958009001a2efc0878049155a061c27f84f9142e154a204c6e30abe163400783e515ea2be4200886f062215a42b690bb219e05041f487cb08122eac22287b5a2621c3a371c00f0ad215b4428800f07ca2bd43a983e5001e2bd457c858d080221bc188892d0dc61024497870f00b63a9c3da910915ea278c0a084ab0f95278e2558bd6925f21bc188840900b61ed449746e38dc6003a496c3e5001e2bd457c858d080221bc2b4856d00661c3c02d8ea70e5e1ed449690cf125f003c57a84ab175524b62c6800f013e002408682cf217238ca204c033006a00c42048b9490df2bbc4974753819a246c4348087221d129e0078569125a003c1f28af5193a03748638af90ad215b464a80470ea62ec4018870f00b61c4c75387b50e9e06940b08e3307d201cc222809f2256129c03e8bc308e603123a9c00f07ca1b8e2b4856d219d163600783e50ad215b4371858d0ea6433c5d847bd81e240fa371c5e50ad2175c2b5856f03fa1b8c10782110416081461c8c0f184a074c55e90c28dc707f42b5856f18be080c0fb8c348b1b1b8c00783e515ea2be43a98c9d01aa00c400785690ada0fa44968445192a011c2c687bc8f972f5c8078c028ea742bc371c00f07ca2bd4863855f0d6e315a200c401001d0b3600783e515ea03545e782cd0802323a166c081006215a42b682cd0e3e214404f44dd8c72329a1f2c00f2162003c2b4856d0bae0f942f1846d07d110265cd90cb17410f9600783e50812037464c44098dc6328c2b4800f0cee24b43358c9109ba301416884f90812278a26ec569001e24b464883e5193221bc2228a110dc62be484f8a1b0f96135c26e8ca10ea62f040c681388ea705943a947cb801e0f9484f86e315f221bc2228c990ad224b464880110f8e1f2c392904913ce2f024f1c5690ad627942d489e294372fb42049102840f012c1034a11801e01dc71946e3801e10b485186e293cf059487649bf80c61b8a4c8c0db01aa2e7a497c047008a30b2493c16523fe454248dc0dd125d1d4e23b875291f702d456448cf8bba178c86280c30322125a462d00d192922ce4cd80011355220e0798eb690f70e044d94851888a0fa2425c5dd0bae1912420c2251c39203e2ee85d70c811d5e428800110951a961c883888bdf11cc29a85408b1b1054389440989c22fb2200c56912590f962b4856d08560f921dbcca11922138c5f643ad872a0e221b9cb45124d0bee46784dd09be2fa2168c04b01fe0bea123c6d70a3d02de33586770096013c27c40b388be1492007c00f01663234378866b0fc2147c643400f8712003c64380b7191a15a42b7801f107a30542d3863b0dae30f4634824712ce0edc1d6880e840f03dc72340b78dfe3232007cc87191602cc0078bd30bc6175c21186b7191a314c05b8141219630545fb820b05a22b04103846b0dfe007c169d1f11c010b4649480b30a42007c36b8c6905a60dcc26b855108e61004168437389e2033406a80af174d0b4e2af82d1990a18fc1dd8c3c840f00ec2b5856d096a12b422f85570aa210240be90ab009603dc0c18f04837b0cb4181899282fb19ac33b85570aa2063427c412988be458a059c0b30ab6322206fc0491321034e2b5856d116502ce644800f17a619ac33b90d517ce13dc26f89e0802324a4287400f801e0044629810b041a082461e86ed1829003e0598c85001e2f9c0778129174e05f4086873301be1d64069417d8022314c2b4856f059e0b541698c1518d2098c0eb4129801e2f9c07780b3190a0044629810b0bba175c06c80df021a0b3c16a8c150dda3f5432240df81de010c642801118a600cc2b5856d0e5a1ccc39b8e85081e0b442098c830816135c094830110f630aa007c0b3190a0044629810b006619e42b586630096107c06f873301ba05f45de80410e1e1d5c1038c1505ee0b54872810d17fe03b400781bd03820bec5d38249187a263447d891a85f715bc2b680390bdd081e0598c8501ba00cc20f801102fa2ef4020870f1d4e037c399804b021617742b485d70ade15b401e86ed040e0b3c08680ed001203c40168bff01122e9c04e8245107a1912103c01102161bb461e8041006615a42b782fb03ae30ac1228e2682fb02cc64280dd01be1ccc20f804b0022314c01985690ade05f461e8373182a00f45568bff01e2043416782d305f63f540eb8c691856322c122826314222e9c753820686e7037c399817d187a02cc64280dd083e012c0088c5300660b54872810d17fe00140078aad0e1e00e43ab8ba7049206f20bec04b0022314c08586ed182a0b54872810d17fe03b44df8aac81bf02cc642875906e6034e06f80d302fa30f45de8c2b07f308541448cae86e700cc0598c85083e3a140228c2b0022314c2b4837305f6))))) (q (q (q (ReplayFast.packedGroup 6 0x21a45c9863d07f22ec45ce814b17520f0c2c7800f172e004c5cc80f302c601441fb9039024d01460a584e11751004e004814b17520f0c06f915b172a2ebc0b784e3223a2002007c0d500160ec4434863d176203445c983f9173a052c5d4858f00260124556800e802700242b4856b007a0144499400f801603541d880d117260fe45ce88690c7a2ec40a58ba90b1e19ac33b85e50cf215ac5cc800f00262e8c1a689b3065a2e94145813521b613ca028c5731735004e007803b040e002c06a83b101a22e4c1fc8b9d10d218f45d8814b1752163c00485690ad62af45cd85730026062c0ce8a3a80272e6433585dd0bca19e42b4856b174a0d3c0b389b31476063405e86fb075a2ad2007c0d500162e641d880d117260fe45ce88690c7a2ec40a58ba90b1e0334004866b0bba179433c85690ad6003c55e8b9b0ae6004c2538ba5069e059c4d98a3b031a1bec3528afe8027002c06a83b101a22e4c1fc8b9d1736069c00488690c7a2ec42b98b9501e2052c5d4858f0786014402b80370ad215ac010807d00c22e940b380130e0628ec3d28749031a0fd41fb814f0a762eba030c0090c7a2ec45cd8573172a19e42b486630516062c86d8f35175e2e8417b816905aa283a007cb9907f22e7431e8bb10bca19e43318ba3069a003c0108061174a0a2c0c590db1e6a2ebc37682f3179a05a449f40618ad60cb40b389b31286163c05f81c11751003e1fc8b9d0c7a2ec4024856b094e2e941968167109e26cc4a18e470b1e04c40698ba880170ec406e80cd0016246c4518049010e0fe46368c2f037e018400784a7075e31ea030c56f0ad2401c60c87cd17ae01841229156801f03740058beb076200242b78569200e30640078573193a246c1fc8c2f114631b406685e50cf2300c1a681e7037a31ea0f3c0870cd619dc2b5856d0516030c467819109ee44420dfc0dd001600242b783b10ad2401c60c800f0ae6327448d83f9185e069c0248039010e391c07688a3019a19ac2f286790eaa1d6439981bf17d6079c63d828b0c7643a406180c713ae0d3414141bf98da00e41db400f81ba15bc1d88569200e002c60c891b07f230bc0d380490072021c72380ed114631b40078c7b037e1d543ac873303ce2fac1dbc20714122f5a0f3c055019a0c0c82241bf834e01540df8245212d003e1d8800f044203742b78569200e002c60c891b07f230bc0d380490072021c72380ed00aa033414584a71ffe030c5f5824502c206440df8c9b0eaa1cdc26f8126801f002c06e83b11236228c007400b87620344005863f1789002e005814b890e0702005c3b10016454c024915b05a200e40438e4701da18f40a58bed194205bc1db414b8cd619dc16884fd076201240a28039010e391c1fc80cd1c92031c0a8922f0712052c6188ca30b1e32420a5c56f076215a4803800907a615ac4d98ceb0ad215ac57f8b81171a0e4435482bf03cd002e0248039010e391c1d883f90c7a15bc2b4900700a2033433586790ad60f9c1f48e49018e09cc1458805080207040a58ee1001648bc6058c1718260e242c7887a829703b4004856b17be2f845f18be90c26069c1e1904b1366052c3af41c18ad615b46f2400b801210042b98087019a0fa406383b11c92012401c8e4707f219ac2b4856b040e3b84098922f01a60e240058bd9179607045ea400b810e392433580cd018e48bc1c480090ae6058402480391c8e03b41fc85690ad6002c16b88a318de309c63581c19692163c5c6400b80aa15a4086872d0e661d0c3ac90e103822fd4619800b1692053a200c3b10c7a10021f4c3b10c7a0fa4200c63f19590fa62b783b10ad2401c31e8087009200e472380ed07ce11cc244848707d203342048169080110261fc80090cd617742f286790ad62fd45f98bdf18020fd40d384a70b1e1ecc37d834f17fa26cc3b18389072a412a200c56f076215a4803863d010e012401c8e4701da0f9c2398489090e0fa433c866b07f20154066800907a617742f2856b0812129c37d834f08020e2406182730b1a2b3c2b98aa907ea304c2c787b313661d8c1c881ea8b1b15a4518852d1465129e0c5828b018510262d68bec880303041d884730912121c33c866b0bba179437d834f0712100431f8c968803012401c80871c8e03b41d883f90ade15a48038051080218fc61b440180120f0c2b5858f07ea26cc3d7814b18260e541c88a888297002401b85690ad6069c2b9870102962e321f4c67907620fe402880cd001200dc2f285690ad630cc60e8c0717de324c65481a707d20f0c2b9858f07ea28ec5c687af03161c041a7814b16550fa60b0816701860a2c63f43e78762021c02480391c8e15bc2b4900701da16b41d883f900aa033460d8c31180a069c0b183b7018e09cc1458c7d06061d8409243b78242015c00484730912121c1db8c91024e0f0c39e87a707e50ec606d80dd0762264461f80870b5a31021f2c0f102ca3892089c4131d09003e62b83b918d9002600785690ada0f9c004858d081200241f482050802163400783e515ea129c617855f0225129e577858c8227129c02a81fd0ad215bc5e58c23173a044c5f18b5f03a60b3c1229021216a1d345fa81a502d605b45da86e31851129e02a81fd0ad215bc5778bcb173a044c5af81d3059e091461190210e9a06945778113157a309c1d78c2902c2) (q (ReplayFast.packedGroup 6 0x47a20a5c14b0246015c00c801b00da06f431186af1e961bf43f08715037f0e8c4eb854d080d06f60a5806b00d20ca41a88123026a1b2403685bd0bf61bf430e8643054a0a0c0f381bd037e232447189b30b52383a0dec283037a45e446341e780da04d403585bd00ae22fc46085a91b4506f61bd8ec11dbd052e09186fd00d601a4194805706d62b5c0368135029616f41418da3007200f40de8837197a09246a341bd807a00fc6af8d3d0ae6219a0a5c06b00ae00640f9836b15ae01a41948123026a1b0c033806d0ad6188c3578f5f1d2e167c19c85a70bf6191c2f587bb00ae0a0c1a588b5123223343b38892824700540a540858bf61874321403b807600f46a382d71a05017615e864a802b06f402e8015054e079c34e8765105e1c2c04288df23320d441d888f6810b04d443381e700d2019c035806d010a0d440f4408580ba0e2c30b81bd0d3a1d9441587710f1615842f88dd5010a17ec11482a704fa20bc385876903ce091402b8ad700d2019c035806d0762094412780d1024607a68cc8842824700f401f806b00da048c6bb8537088e361404f81e90e45048e2188039007e1b5c2378853088e048a0f3c1bd072e01720dec05d002a06f40f385fb05820c548668235109d0c564948892858320dc0de91e5233220fc152805d037a4664141917883cf227c8f285ff054a43348cc823511be2b9448341bd837a005443a41bd86a20edc41b836b037a1b5c160806b00d20ca401d803f1192079c48041bd86d60d4402e81bd054a0b04464869d063a0e2c0ad91fc837b17ec76385a7037a0b0641f805d057a1a7432541bd80ba00540df88c90d3a1a0c18e8a510d710676386866080bb015c00bc06900ce01ac036883a802b06742f981bd00ae0b0400a8325119a22d444983650d3a185c7aa839911d10056160819d088a015c00a8315002e0c8c4424017858206742228015062a17cc30b801711362414114835d0729005e160819d088a005418a85f30d12005c44683571ddd005e344850b109d005602e8017002a006c197431580ae20e4433838b058612bc188809b007600f46f48351037a2b2c1538892858300ec01e82c101360c541b38de8862b0b0401f8f7f033a17cc02b8315065a22ac482861707161a247aa86a911c50cb601f8f7f033a17cc02b8edd07f222fc32888a6862b0d448cc42c1833a17cc0de82c1062a0c94196835720310cb62ff832d06a2433411a836111910cb60de8325062a185c160819d0be61a747aa43258d1a233218ac2c1033a17cc02b88a50d1a1a7445c888911750b0602b8e86833b06f4160819d12160c5402b838b11690c5618a8057007a00fc19685ed116a24642c383250b4e2474732882b0fda3bb4474432d807200fc44e832d11963964469432d8d1a1a747b7832c833b0b0402b803d007e0c5481d819d115e2434447838b0d1217b48cc835106ce406447e419d807a00fc18a903b033a46641a88367080217142df85ed120a41f44794401807200fc44e8057080210241168424833b00e401f889d033a224472c889487f308b437442c1837a0b041fc44259162396445c440992a210221cac3950c99102602b8039007e22bc76e889d0c9a18544584323917e22ac45386890645100647f8e5912050b0604d890b058224643448057116a0d8c153838b0a162b2c4808311058612ba1fcc1bd00ae22d4466861706ca0a9c24988e887eb17e4192432d80ae00e401f91fd1c7e22bc30a889d116106f60de8846864b00f401f86d4862b17f42ff888e837b06f442e83870d521a2c034806700d601b42b382bb108506f60de83e7109d06f634581bc858300f401f86030b1506f63548357121d048e01c803d007e34fc65a8d75049a1b5c6b44057837a0c9434083f50582015c474800112020f9c19688cc80af0b0419283f5037a0c541fc88e30456135440e812300ae2392091c7e50ac21af428081230cd210cc47585a711ea3f1447340578d0200e401f889d11ce015c47643f9862a0b041fa81bd064a1a7401c803f07ce231c0dd868f11ca22744768b4b11cd0c561fa832500d2019c035806d062a2a141f381bd0002213a18ac31905820c940de8ee910361f1435e869d07ea158418a86810d723ccc28085a707f21ffc15c8401095e23744688fc511a62d2c465440180d201ac19343f980d200ec01f806b09a2133c1938cfe862b37741b2831505761dba160c1bd064a0fd43408f5d10421c2c40d87c50f0a0d8c2fa869d04e600bc1fc8319070e45ec1d88e670846083c15585b305821f0c021805a87f300f401f88f30bf2161c81d85a705061ae21fac9290fc6224a1dbc36906da0edc44643e9a33224a4466432587d224a409a81bd00d200f4035891911d2000448083e7119a0c9418a87e311260d7c0dd8a151a850fa6494891e87cf0b0c17543b78002222a1d8c387075b0c641df43938a6a299a196c2bb062a207a16ac4c120d10a0e18c831d118d081e1ab87ce837b06f40a541e7863a46f20dec929122a06f443f91cb0a0a24420dfc905026a241a0dec1a1122906762f685f51135052e4948920826b1a5430040df809a01242f485df0545034e2128392817b054416591ac810f02d44ea407d84aa3d9a030c9291351015e29f8a7e80a300241e98ada802712140e0400f89a64372005c0570012035406883b10016) (ReplayFast.packedGroup 6 0x17ec1f9837f0dbe261c33386db06a20ae44ab899f04560cc471a882f0d4119a61f9837f058a0b1c16182b90dfa19643ab866912ae267c11583550d3a0cc471a882f0726399437289971346149c299856714f6266a350c62d13391a1629689de8cb3261c4d345c78d3a26644ce8685097e14b42e386588cd3261c1f9c2c300c10dfe16183f313260dfc1c18387210626dc8e589ab0a0a26ba1f9c37f0cde0ae43868669245e472c293870f0d420dec4cd83f313391c3e337870d06f21f82350c37b134919a61bd837d12e10fce34084c10d420fcc334470d86f60e044d3437f8e1a0dfc1bd89408e1b0b0c4a1838513251c062b08e4285c74224314866b1cc101ae33c806a838b026c17141c381f23f9a02ac00d0e661c843ac81c50386015450546ef883e24a444146ed81d210ac885428985123c42374c0ef21e906c60d881f68dcf058c0b58cd48dc7278429e89ea8dab1604837404d809a086403d46c99b52491c6d746bd9d961472352c55f1b7d093612685738ae6259a34fc6a9060d0c3e5a3830e8927124c296853914410dce685816b19ad0c3e1b9830f17151a561498dd10bd51a4641e82f28d1f026c1618369226d193e2e1864f0a2119d634e8a6c8ce70b140e946698d020d5c36742ed897e0bb22e7c68b0b9d19962a488168cc30b2c0a8834889a310d426846519c3619446ff4657843e089417b46518b6a4452326c231110d192e07482570b93022c89345c78b92171c7a6417781e605dc0a7462d8a5a184c37286e70e123f2a311c0f309be446a30dc21b05e5121e2138487228d184e296882d1fa5183690387268b2f165c6ff460388760f42300c6bb097e1c5c77145f98d1a15520bcc0f302f205322f8c301153500160028a6a8bdf001457945ed800a27da2e6c005112d100e00284028acb00142b245c5800a377a2dbc005229516ce00287fa8b43001482a459f800a3e9a2cec0051e11163600286ee8b1700147854587800a3c322bfc0051e0915de0028e4c8aeb001474c4567800a39a22b0c0051ca514ee0028e468a6f0014709402d800a00b203dc00500f5142e65f82491a91140630e922487af1b141eb44fd8cee19b433986650fad138e85086da89ab05c474d42278c36089a268c3871495044e0238112899f2a94004447d8a5a11f2257c6a30b41129e2ff87d4893f17fc46b43e98bce0fa2091c54b0245124e36f85ee8883177c43240bb887202ea1cac695072910ce07888da829703940a5403b813600ea212c0d122a110262648808819f033c522440581363e0a200c09b1ee90bce04d82f285f3026c17c42f581360bd21fcc09b12610fd68a68de087e71afc2e643e98bb63cf21f3c09b233d0f9630f913c876f38cc70a4149857a05221ccc09b10190e562ce8fcc86cb1a1c7e1435d877a48021a5c03721f10cbe04d905a803311e42ae8eaf02b90036077810c800711243d1871f013e000c0068018865b026c2bf411381ba044a194c44900d90c961d98d8e86470594665427784ee33d218accef02d6347217bc09b05ed0bae04180d102d21cb439787250e861d34706814f0a560572160cead00210a0e4948a290a0a2892064c5b71c5d02466e880c9018a12e40488621228509f601887b484a303441f2424f81a2249a114c36106c625520f4c72b0f4e02e400683f283ab0f0c20883dc837f05047a341bd883200dc06e870e82bb05cc0d2414b890e031209acf010c65048e002862d0d6610142d2860d088207c47348f09026213f2036c0d5221101ae00286751d3239ea034c3bd1469019e20d83d880af023c0ae403f806a3f8201ec09b058e0be201dc3691bd100e62e186d0805f099c13681ab03a9006e002804b1d75006601b844908323d0a00bcedf1d26374a002c057002e001400c884e800b00ec002835706fa1a0417582b922ee131200cc3e7000900562f4846a800b20fc00c801500ae01a4033806b00da0ca400288c312760c741b0803d0b4e00bc49b801b1dd2228440a85ff1bde200c4848039054a4864565403d8032005449d8361063a1a3401f893507ea00f201fc019002a24ec1b0868d1dd2206c3e2917b11f100f600a8019127624e434f8f390d7100e601c803d1dcd00be01e803f225d00160358069065200ec1b0868d00d601b418e81230ae217b4774881d10361f943be87c5026a169c2de86b90d2215dc2ba86570d4206e420d82db09a6052c31d8639005e001401c802f196232ec06d855f106613c2002c0d5150e000c002809d1fb2043a0a5c039005e32f47af9041150e3454023883109da366209ac31d02460d84774881b0f8a3ccc0de886c824700f401f8123225e048c18e83610c3a24ac09a81bd12661a7c0a58057117e494448288f306fa1f6a09ac1351255048e5458057125222d42d38929024606fc0a5c5051249048e2d389290c3a048c928814b037f0fd44748e0f1239052e48288f310063de441141239252048a09ac1a11101048e0d0887e8077006443a401b80ae00f412282a703762b5c69e4019824601ac00c919900d20ca400d803a824700641f440859ade32dc1268d4080770c7401d8d8e80371bf4091401982461bf40a583690246015c00c801b00da021431186af1ebe3a5c0df8f4a810b021409a806b00da16f20f3c37b093d0216091814b00ae0db456b8084837b015c00c806b03e6))) (q (q (ReplayFast.packedGroup 6 0x19bc92048819dbe21fe7498fde90f703047504879871647f47168ebe811b187c2458ef501191b4e18e831915751b061bb834689b70dec26d444d8716113225ec4bd0d81136e34084da8d831b0415e86931be9136e15f86d312ea136c3c184ae87970f2c22147a7855e3a8426c8f9721fa37fc3d340df913a2e0c0f04005800a0e6c53a80df0bd921d600280bd073629d484a80df0ac121be68b84df1b651eae2fe8ef50f560782436c31903cd21a611d88bc90cf114424d482d8c420abc8d14325864a369209bc1370331128e0b28b7a841b080c1068d4e88ef00241e984a285bf4374812838308ee1cb20ecc82d05be0762432c67915d20be22ddc50514b10ebe1dd83af1ae116e62dd85b900f521760d58ab290a710ac8e24341a09a0d04120810900592146256861f21fe33c219bc85102ce0cda428cd3702e2335a3e6ca131ade0ebc6b943bd8f9a0eec1de484f909e349c1dc8d24909f0eec695484d81f200b2423ceaf1c192116284850513a1210e07491631ece118241fc55b1afd1ade6ce86b71b8120ee2ad8db690731a9c354899a906f03a47fe48318bb60a723ffc69d20a61ae21aaca6906aa2c623ddcdff03560a6412147958ab61e523d0c4b7096a01ea32ec0770cb91e562af8dba8f17156c6e1422f839208ba35ad1cf03123da224ec94d0b52253a24dc62f09390ace2ff8e6a815b187c25682b31de1023624580ad22c6023424d465381ca114453a80c685170a2c789864688df17f42f482410ca611bc25b8e0081230394048449d8c6a17aa24ccd211a763304079806d1d4a049a1aec35d0f7648520b6c49902da058c69a44999a12059c68c42b3a2761262024c049009e1272158c2b1056601ea327c8030f2a48c2316c6d10c9e1b3a2c8c4510c8d00e62c883810a5a18b435a88270a221c1c01c437d86fa13122f7ce570d9e20543e98dc70f4115fe413862c8a873bfc1424541a2562cbc067452b8a56347c0b58cf28a73012c098818b0afd09e677c827504f233720e2c0b5166500660418018835b07140d644778e4a033a147c28f0ffd0dce23b837302de1e2a0f4c80103d21cf2297c0f3223505762a0815d13f2150c4f5415d8a5e14e44f840d981a20572001c0d90005006606e8018887f3e3441841bf81aa440a07dc0fb037d0f7e21d83de83c3187c0f04409887e10222c6c3430b1909f606a827c878f0e0c1e344038d66100a2a0c94912a614b44a5452b82de05cc66544938a560562199c54109260cca29fc19b236e03fc01645358d6248da1d9cd731a220bfc6b3406980d20ecc6b9452b8d8e3eb219ec6c7067a17bc33e438f8a7e14ac1c789ce8a5714ac29a89f08a7f27e44e5853f13d505de04181768ee717a40da85668e2f21e4422800110991b8e56e805f21fa122c21c87728d0b1a144fc871713d11a1637187170d0920ce4ce8001135920c681181fb058a0bca416c2f103b11f8e3f1816902de3422415c0e51e75208e23785e9036a158234ac6951b95207e19d875681af035c06c8d7c902f34440b68d72901b0f3426648099252251a402c95d12b20d8c4da47ff835e07ca2c7c58f1b090ece1d98d668b1f353c2c78d788ff7182c119826a8fef0c0c1808d928fdb346c68782fd1a291f0e189917885170a2c70f47578eae37141dc8d668ec31d8466c816b1a191d860b28163199d1b9e3b08d2886471f0c37383228fcb485c1ba47e39a72058c68f47db88d61482055d02305ed022604480aa802b176c00a4099887a02620d8cdff03620bda3ebc241018d19ce2eb85e308cd0bc617882f4845308a44b5835f131d171e84a86610b8d0bc633982f08fab0cec1ba47b38d8a04143d98d2e8f9f16dc17a47cd99660ee465847cb858a0bda3e1c6e71a111eee1da8d90877b0ef465c4215842a06c2137c5d70bca09ba3dac02b03e5098612a82610bd51ece1cf81568f5f17647c945838baa160a103c207136504de09b819a84cb099489447a78bb24822133c00904ce2e7c61d8c43049a30323d1c05f0a9e4312329c5db0ca51da602187688f1705cc662476f8ede36241dd8d608ee3126c24e843f081518ae81b862b1e5d1dbe1dc83bd1ad51da60228041198d1d9e670816d19911d8e66f816b1a211d860b18d1089ab1354674816b1a351a962ad86a4865334a465b83291aed1d7e2b38df08eb3086c11082f68eaf0a941dd8dc48eab1acc6ff457382ca4402124c2490ae51d4e2b785d70cf23e8c17b4735852a408a391c5fd14191c5e299852913e1001e80087bd0e66001c3d483d88e1f20047f59024866714bc199470d8de21bfa251c5d70bc611aa04fc0d90e0a1c4c392871f2202128c04f46a18d421c3410782011aa51c363508d4b040a3592350c203042208346a644fd9aaa08046b344e989d213f20eac73503a919a627384fc8ccf08449094659842a07ca2e3ce8d0059142e801897d06aa255223bc16502c605a4666437f927e06844c4433199be11dc6bc424b841208346a040038832000a042c0850496142a15cc2b907e60cc430786fd130d0ae61f983310c1e1b0415c899f0dfa171c32c43318cd20fcc1bf866f0572199c2fd86db06a21a8432c870d12ae267c11583310f261c240d089410ff2275c4cd899713e62672386c3f30cd21a8432c870d0cde24a44af8947227e419c15389728e1b24a40d089d48d43) (ReplayFast.packedGroup 6 0x9348534051803e001c1378003048e429a001c01f000619ac2ee85e30cee18ec31e8aeb0dea10a42798497040d007e28f815d0dae007c08e8129022e01420aec1171491047642581178a3e175c33188d70db618e4046c0030239014600388cb0bca175c13685690491001e001808d022e075c028815d003e219457485690ad6001c85e90a51d9a23ea0aec003011a045c0dd863f0fb501460468abd0cf2014417b817d0006045c1bb86d70bba19ac37a86770cc60dbc65581c1067a05720e0c5e50cf20d3c1c7815d0d0a3bdc29c82770a750146046822102fa000c08b81d70cd617742eb82090dae1bd41c4864101d601441b4851d13ea12d40e09139003622ca028c66b0cee19e4338856b0cc6402485c84f700a23c3c17d89d08413075c33585dd0cee198c34883750faa0cf437d86ff06b5075e00483d30cd617742f186770ad618f457590bd08ee10a405a8b6d038a13cc24b8ac516b60fc45a0417d811a000c0be863f0377021c2ad8caa82fb007c3ed8117811a15a42b7900702fa19e417c811722ae04a424585e50cf20d342858250822f02342b4856f200e05f433c82f9003e0c845e6811682fb0234001825f0252047685e8086811b17942b485d7011a235c08e826d03ae092208ec8d7011a17742eb811d03ae007c468411d91ae02342ee85e50bae09a40948644811b235c5768639011a11dc3b58520811b15a42b7808d107a007c28f408d91ae2b54001866b0bca19e42eb826905f22064046834d0a3e1c54285838f18dd001e2eb8663000d045e2b4856b131e262c4c6897b0b320abc4b74003822e000c13382090b0d000e001817d022e0824169801f15d219e4179811d0376179432a850a85a705f41338209101e1c341d54209800605f408b86790cc6432c2a8400382fa045c2eb86630006147c003c63f0db5000e08b817d04ce00241e985690ad6147c00f8ae910ca001c23b85ab179a26244c5898d12fe16a428490a915ce08240014007803e2ba48ab8007010d05f608b826702fa09bc16985878c7e429a0bec11705a6147c36b817d0b22456c33585dd0dee007c55e86770cf2198c2c382f706de0cf445c85568b0f045c07585dd0bca227c8e9417d8a3e1b5c13390a7022e0b4c3f6851f003e03ac009866b0bba17942c38aef23a61f84151848902f91a4600483d30bca19e41bb87e50eb2161c3a942d384ce17742eb82d30dae1902169c267022e0b4c3ed85dd0bca175c51f86410e1a1f92169c11704be1f6a133c1170c7a18ec6f98086822f147c469811704ce007c169812921b215a4865824885a7045c42542678bba175c36b8642822f234c28f88c70bae198c36d856b0ad20b4c46d869104ce228408b42d391a6147c46382d30bae198c36d86390ad2007c2b7883d0bca19e41a688df11ba1a4246fc50b0375237646988db8282417a169c5d70cc61b6c00f85690ad60474348814121ee01cc16948d38a3e235c2eb801f0bba15a43b5864503ae234a46bc51f118f1b5c57641d78cf215a42b788c703ad234e094824891a302cc32242519bda09423b5c01f0ed64362126d0cb04991dae33c85690ade20f417c8bc68b0f088433586770cf219c4331876b1ffe161a463c8d105e909460048bd117f62eec269825091670bec4594003801232740018bb08b572ba433c86630aa3088480e44cfa1920bca137c2211ff1093613780090ad231cc6568bb3049a30821adc15d1955099e33c8075118d080e10182011871092613383bb001215a45d18c11049231c2187c553073e1542103c30f1955001e6f685e50cf20d3446780090ad215ac17c850b003e1494103835b088a002c85d90c7179e16ac267800691a300241e985d70ade08747d1446b831e421a0ddc26f00120f4c2f185d708d615a45708c11138225fc0dd895a919f106c00448cd870e2662465d0cb21b1232610f82f28d2319e42b4856f003e1b5c34848c7843e0bcc08b48c3803e02ba460c25b20ed22fe2fd907a917b01d480748bb9c42402c43448b9895a147245ac1591fd2388244fcaef05451fb612f812880cb01944df47db80120f4c2f185d70fb51f2e81187cb03e51f5e1ba87e5058646b43eb459183123e0217fc7ed05fe227a27ec6c50c3a12062fe85910bd506be2ed81ae841b083427e445d88ba114416542378902126a00ec023003a008411b85cc9163109c45547f79aae1fdc68d48af885612e2455c45f124506be0d781fa914f154c8a08556913b227421c8b830159229630e861f0aad228e2c5834e8b8f171c0a9802c914301dc2de489f8606355244dc39b04763a7a44bc0dd22490d1e578834684870ff4121427984f235cc6a7827b19bd07ee0fd81f2912b176c76841fb819207ea03ec6c3003e039c03e45c9855e007c788407d80fa404a08fc1af2455047608f811d00de444a2bac0e90b9111b681e846d0aea0d3a226c44d15be2a344c38a9e911b14b48dd48858ab62212165c6c7249109de26582cb021109ae13b8d5a848708c4121826a851b02d448989171119090e7dc8e2b0531046e03b811a818f031c121828c91270e1c3548eb31499160e00f8582889b0e0422648918abe1bba447c929154d223620f84f08b0708d430485830f5e17aa445c319157101f6073807d08c900be305802e911336742ac8d9a910f01cc05448858abe36b2441c39f2112)) (q (ReplayFast.packedGroup 6 0x34440c68d83019b108c89640c382c207f4038807900ea14dc112821d1a82353c01a8cb71ae6015466f80d51b0a0c0c871873d02560494050c4df1a5202460c38d82810b435467e405581aa353c0228d8500fe43bc41a8728805f034442380d8805303540688cb71fc6337a006c0290ec634440b78d830dce456c6be841f02c2023c06688170342044c65b85911026394407680f919fa003409c802f1b0a043c39984ab088a11246bb90f100a9003601486e70ec634440b78d831b02204c07c8cfd102e16446b7816120ca05640898cb7018602448ad8d7d083e023c06680431d0a1ccc00682cf06be0b5c0508d41088a08740e8836b0a45015609c8d851ade07f465b8d41010a0b5c0ff80551a9e15c414a87b520d500be09c8d8519fa03bc65b802f021a1ccc2558445089204ec6bb8d41010a10b41f5857100a904ee222844907f635da09cc20b040a04e46a0402f9ade07f467e82d71a8200bc6c2820502731cd46a7402f9ade33f416b8d41059e28e42c086d5005e0fea089c02908b61d8a061c0291a2205bc6c186e70186205a048cc4b0062097c65b402982c200a46c1817302d205d466f8d291ae603fc79a808f103e0552014c1a102c204e426b84ed1af23e7c67e8033012210540238029125213c2048c0dd01aa03446be8cb71dc2337a014c1610272139c27780911a523e7c0148c4b03fa044c6b3820d0422092c0d48d85065a07ec0fa806906860a3c0af81ad0bb215ec0ec82650a25044e01482cc812304e42768d7909de135c014816102ca059c66f8d731e6a359c09d853f02ca337c20a804702c2312c0858113033e157c04887bc82271054078810b18963ad40898091947202446be413b9ace07f41068211049606a40fb82951b0a16547a541138066044c399831d1fd90246244842b012104e601481610275030e2c8875680530584014802101da03dc07f8d2902ca059c66f8d73019a154424a8489092235f46bc855f008e150c843813919fa312c03b806f01860a54149820d13620edc51c4543883e03dc67e80ed0a85154607f8d2902ca337c07b8cfd01da00840b080c500de03946be855f083e04e42a1c4d7016a3ad2066c0cd01ba03142448d7c8a7f3e7c67e445b82c2312c12f436f989603a422d836e8a7716b409488ab003b17fc00e44ab8f6212aa199c333128914e63df88be8a230ea4280829c811717f421c861f1de2022c130909681cf039c46044bd810603bc3a5874d0e4a1cdc3a1872f218220040a6800d204a1ab425e412581e60c0c092401380fe010406a80310026447a0abc2e102ad13f628d832289f3099c09d44f794c6293c26d8a5489e70d5c44040939ed6024c06544e986ae3c5428844e5900a31da205d235220e102a22cc45919aa05a4679445982ca05cc69c444f88b2113c10144e3936e0dec4d344dd8c3e1dc21f3cfcf07cd133e04d917c893717fc1044497a3b22acc26744938b7a1902049c09304050dae1b591850c1208d47f987b909c601c410d875a890724a44e844819ca2110a096c12d005911760728f1c8007000c22e401d8006007211bc003046d11de001857488e3000c240446f800613f2232c0031139118600188668597000c16540c78006031a200c0030f4d076600181d8845f000c11740ad800602b2130c00304c10fde001884287eb000c24d42b380060aca1f8c0030ca50f9e0018492835b000c0d643e580061a521ebc0030f650996001826487ab000c27443d380061c02144c00305110eae001864a826b000c09a438b800629d212ec00304b9024600180908713000c1eb436f800628621adc003140d057e001815e867b000c2e643378006398217dc00312c90b86001914c85b3000c23842d380063e5a168c00322890a3600183e4850b000c200408b8006022a140c003090509de0018284820b000c082426f80060b82136c0030c65099e001905084bf000c8274253800640c2128c00308c9093600184608493000c2c642478006372a07ec00301f9083e00184e48413000c70b420780060fd2101c0030bd507ee001867c83af051490841c581360b0c45141c1871641820ddc5db0bc219020d7c62105b106760b88d1282fb17d42f9895a82bb42542e3411d82820ba474440e39c3e000c07185428003266400089a8822f0e044c94111822205d419b4111866e05a40b98cd282030c7444540b78cb207ea04fc61710f10236428864880cb08d4237405182020f9a027c281035d00e61ab80388097113c429401f84a62172009c041013d002e2ec819c801314fc0cc40078d161802001c9290012000c2b58569000e429484f855b1942004c64883c3008e002c653841d006e18fc620820f00b61e943cb83dd003e135c2d483f6803f001c2b58569214a14145ae4007800e000c6514007800600241e9800709ba19ca003c01f0c72001a00fc003213e0714467856b0ad200242b68c99001611245d6804b003e4444214857d09ae2bac87b8c3104060a32025cad51185007e0018009016a32442248bad001619ac33b801f16b6143c27c87c705a21eb439282c1180a44144f3816108e62b745e0401f816a000c5b780090ad22dac1ea8c9102221a0c75c8b62800f329c001c003016e0194027804b0ad215ac42c886b10e216a44624003803e000c31f808c8007014400180070bae198c36d880f0166) (ReplayFast.packedGroup 6 0x20c0b0814d045a0114031837900320344020874b0ea21c9439b80b90a5e3fec30c82bf00aa1ab430c8d670f0e0ba406680351a8101160698d110032004c0b08f491ace01143a3873b06323fea022c01900c6034c68880b100a601140798379010605840bb814d045a004c7a48d670c320ee403c8e370eda39543c689f31bf2200c55c407980263d246b3830100f2200c4bd40798f261c244f9899a80ab3fec15f8079077238dc3c884c4808b034c688801900a609cc068804102c212a470682a10e521c9439d874b034a01546b38079062e353c05480448163051405880d3032a3444079806300a609cc041816109ae153429787390e8a053419583a481a7435400c40638032051405881990326014c6b9827b1a9e09cc009909b0a9a07cc164844c8033014c041816119fa03c40698d1100321cb417587431b0605340c7887c8033034c6888cfd01a205847f682cf0032383406b8725031e1d2c0838d82803333f47f682cf01a6344406881610032069403180d780261fa4034401980a618642398cfd200205147f680d31a2203c404180b102c231143a5874d0e863a9c0a6814f097e00641bc81990a4e035c1988d7d1472030c7478cb70fb201b433d90de81af13b47a88a38803305840418cfd01e21d2c3a1814f086e014c0a6822d0e9a3a9c30c847301a634446248c451ae6063c6c1801908f635f46bc8d81116232dc03690df0bee174c1ac40d399fa03c4019814500a6020c068804101620584622812103260de4069874b0e9a1d4439287370e861cbc05c852f1ff6053430c86ad097a0afc066822d08661e1a069ccfd01e2014c04180d102c2069404687290e8e02e40a6814f01a61ce439790010c9e3fb2069c053045a18640a280b10242064c1bc80f10066020c068804102c214bc7fd86ad057e1f0c7f68733019a38dc3c3876d0772388a066c4d708e607740ef8e850e06103c1f783c10193101c6bc408d99fa1cc439d900109fe14ba029c145016205846248c45084a1ca439387310e761d1402981db011a34440c9852f1ff60de435680c919fa40047f682ed02ed03260488d67084a1c9c7538053077235bc057824b1a82023468887290e7614bc06880410152093a057c2ef2132091413190df196d02a601a85030e25024600980fb00aa0ba417384ce811b435402984250e521cc467e8fed059e02348238068811b093c031c18f0ab6360a029c4250e4e1d143948731010602c400981611a9e420c14c83a100c633f40788fed049e053c16780531a22063c3f48d83111a359a029c16119fa1ca43988fed0e4e1d14078814d06a64004349814f097e1cec6248c450a8a0c1402987e680c7004c0318089a1a2359a031cd4f084a1ca439d816100c601e61808ffa80c7435468840558282004c18f40538e4e1d14394873102c231246228cfd01e240047f690e5029a053c25f835314c20dec8f14045a0463502014c4df0ab21bba009c045005233f40098d2902c206040c481851a22360c66f84df0ab6034475486e88053004c45e8d28802700a40098037009b117c6c04037810e157c6be402f88be118c6be88971aed00a6009844500520c440b08cb7010200bc036871d0e3e1c6c39d874300d2062c0c88d111b0603cc0938529029d00be66f8053196e004c222803703fa128c13e84730bfa0324714841b1aed004e01b802900e201e40b0804d00a6337c00984b908e612146c1855b005d004e06881fd00ea01c403c8d7d00aa004c0548063004211cc70687290e2600cc08c8cfc8027004c65b40639afa020c05780a9004a101c26b80631a2213b46c186a508f23ac4008406381a203cc093873d077240a46b782631a81015620c910d1aed013601b84871afa43f465b802903fa01d4038806302c201542ae8d83031a013202ad0fd090e32dc06b80311afa1c740d2886308921d3c3338d771b0a16e4069404d9a22107c89040379b0200dc28e404580520c4403440379b0200dc65b84451af2011c0fe807501aa01146be84571aee10441a5827d1a52403c51c404581aa00c46bc804702c2104c13e90431a521c9402291bf220215740488cde808b35e41988475012100de2228d79008e00a418881fd08be118c6be8d77083200dc06e804500aa1c146a08473066211d438c821f042643146c18d4f0b1e09cc0c8818d076607aa022cd79078600dc20c804703fa01d4038807901ba06f4382875d0e320f6c6c2804d1a9e069c02a847306624314139804480ab011c20c803703fa1c143d6834b220a13fc8df4045805207f425281e51a220bf40c58d728053359c1128055011a08746a0803500e201e403a85371a9e01140148d7d01ba07f40b0855f223d00a602a8079005222ac6c040299ace01540b08473043a08940468d41006a01c403c80750a6e353c02281fd1de2187c676808900523f8c6948cdf1c1a1c4c39440c38dda187c1b7408d9b0a108420e84171afa35dc6bc86ed078a023202acd67043a350401a807100f201d429b8d4f008a08946c28cb700aa030c6c1818f031206446888d2919be108c06a81fd00e201e4382912104fa1c946be84450ae611cc25c40c382c207f46b382251b0a01c403c80750a6e353c022821d1a8200d465b80d50199015665b80d5043a350401a807100f201d429b8d4f008a08946c281fd02c235cc02a8cdf0186)))) (q (q (ReplayFast.packedGroup 6 0x15e1bd801700ae37bc3cc83ac80af3b5476f807880ab0154022805306f60afc01880170632419c02c880500ae0efc523879b0f1a0df202ac54f0c5249141d090330d5e0202029c03100b601542a780450062014c02d80630d020c6400b862906c605ec02b8379205e48d40408a950a0a2a62040c0c1026e01dc03a84dd0c7e3cba031cb090a0a2c2a02dc0530d02011418c8031002e441c8e5837900b62a3c0bd8a5480b70c644028057877e39c46e94053806226d200bc057220e014c00b805b14de141453c405b802e015c883805300620a94153805b16521414590405b8a9e40ac34d8045057e3b541bd878f0f0a0c6418381db0db2420a00bc045002e0d8c0318017054e0d8c02b805300620a9402d92351366153c815865f220e01143148a9501820a7c1fe82990c560c648aa8e5b07da287c58f405b8a9e40ac32f9235008a18a44d983190d021fc440d87c522f63ccc2d3850515322c94060829f07fa161411e87ba802f015c88380530062016400b805480b313dc4dd4017808a0dec1ab82bf0a9e015c815869b220e0a9418c80170d02136c4ba8a430f060304412829880af016c029803100ae296c2848a5680af016c02c80570742011444080799252290202dc05900ae0e840298031008a0a9c15482ab00d2018c0228473151e22b445483190d021fc440e881b102a2a643db87c50fa624a48bd84230b4e157c2ad805b15222a5c3cb8f3308963a7426183dc80d31414043406390fe3b5202cc3a100a60164153888e80b3015c1d0837900a600c40228a5d148e298c15f8edf0d460c643c7879303ce1e143848a7d060e076c5398e6314f21fd4537405780a600c440240558b76296a029c54f008a18a437e85391ebe1be48198351073e420c153895910da25a2026c54f0d2d012677a84390c521b144fa86f91de23b0c1118fff04c2037a022c929133100de21c80368083026c2db81fa806f182c101403180620b8c1cf80448063021c01b90830062153c73b91b106ed00de2908273073e153c3148031064240bc844866f246a1b1401b82351eee1fcc159815100820d7412c863f00921dca020cdfb06b900de139839f00624224337854f0c5240bc91a9251006e1e0436040378642010436980370a52040201bc321006e18ec35b40419aa2364413a8d630c7e222201bcdb71ab209d46bf4031806e00c48414037809a00da018c62924a2153c1cf8041009a021c7b4817d0a4200c41d786d1102a1f4c41d8383133a266c3fa8994806300c4026c39f1ed201162a792350c5249443d54041873e3da42a78629246a49443d589ef0d7e0e7c7b4896b246a28044d289c3086a17dc1e39083006f38ec018c54f073e40bc31f80870a421e52017c1610fc614ac22e8795010d00a6060854b073602f484a815d07fe1d7a00cc6c30bf60cf2009c3691fed00460ea810e801f16b429d802102350036494800d128e058400c8cdf008234440088cb701aa004c6be800f1a52061c6c08d830ab6137c014848708ae35dc20d82c080530104688801919be003c69481871b06137c2ad8011196e03540b08d79082a0b02007c01919be004c6be80e5002232dc06a8031008a1d1475380411a22010c0b080f3010201b40a68445090e35e420a84e121ce06fc39e855b1d0a360c0c8848922921f346b987d108560dec6c28d77001e00fc1028cfd1a8202bc6a740138022011475380411a22006466f8161002634a419488910052135c2708d8321ae35e2009c41f0abe004465b80d50082344400c8cdf02c2061c6c184df0581004601b801919be00440208d1109c235e402684868023006466f90fd008234440b080111a5222440268d7c8023004c3a087c10e7a010468880430032337c0c38d811b0600bc2ad80590021004e00c8cdf01c20104688801302c2014c0318127100214bc6b983b3060603b467e8d291a9e3cb470388190c9a122a022c0411a22006466f81610e720114070805500d2049c400852f01da33f46948ffd1c22381c02b8147091501a639c80531ae6010468880630606353c022874d0032337c0b08c4b09be13846c18d7909224314148829700d235f406e855f034901a6126848680c70104688801919be05847fd80a10255015639c806900a70104688801919be06140c88d290c46360a022c74d196e0354022801919be05840d280690ab606446c14045996e035439c874d0082344400c8cdf002605840d2855b1b06061c0c88d291ae61f347fd808106f63fe40bc808d0e8d0106042801919be06346c1810b0082037406a8d7d196e030c51c855b13a90106020801919be06346c18161020d010600c8cdf02fe34a43a6872f1252400200cc0191a5200d46c181890f9a00646948d81008235f48a98cb7006a360c0c48d73030634440b0806921e633f416f8a3908ae1472020c55f010d00d62ad8086803301140698d110032014c139808301a2004c0b080350e8e1d2439d872b0a5e3fec05c808908e6135c009831106021d5c6a782ef03e635040159029081e0fbc0644035808a034c688801901a201040b08035034a01542548e0d05421ca40488d670eae0c5c17780a91a8101560b080d31a22034401a81a501e6020c0a68019002602240298619008a034c688806306f200640688161062201543ab873d05de35042869028806b014c0698d1101e6) (q (ReplayFast.packedGroup 6 0x46440db89d9072a42b2064c0c70c4a274a063c9dd14ca030e2a3800a810b054c04283f88183021c05fc1a1101102ee11991d0817310fc6ff823104d2386410a84ce816f157c3b7405d8d061a741c08353057a0c743bc805d0a2e02ac3cc880703720efc53680db0b5e1c42058c61d093502be31091a10586026c11d86c70bfe126c15789fb23263d9402b805b21f607ec3aa829c815b3da42e540ab857a0e041a988b7029102a62f085db01ca091a026c04f04a501060268040805301340144019809a0062053c04d02b902860268340813301343d04095809a0ac2049c04d0ee50246026882280d70134035408d809a048a045c04d067902260268564810b01342e24081809a16da03dc04d0b6501e602685a080e701342cf4065809a1672031c04d0491017e026858a80b701342bb4057809a159a027c04d0ac100b6026802c805f013403d400380ae01342fe8003005e1bc43758285009e1bf4161809b0c3a1b142a7851f00b6017c2f6834f048201941e484cd04ce064c3d1914f08d9017e1658105079d016e02685fd000600bc37886eb050a013c7b486fd05861874362923b212a0d247108661065e0b841fc8065101a445c2e24057800600bc2fe86f10dd60a1402786fd0586026c362866900ae0d2408288b480af026c1f3851f02da0a0a027c04d050a18743628547009e0712017c5fd0c3a1b1400b8e6d1f66015c017900b2022091c77a805b1dca0134001802f002e0a1402d82c30d8a026c7d98227099618742fe858b0406158473680870df6402c12380570dfa017c8ed81b50c0a169c31c81b705ca2214031855b0abe0c52031c063125228b2031c36311aa259a02fc0870586026c81181ef203a0cec1b98509128d016e30e80170df639b47d986c5000600bc02b86fd0bfa402c123805b068a01e202dc0870bfa402c12382850136021408291cf06e6474c28f805a805f015c00b8fb30c3a1bec73680030dfa1b14017806300e63bd402f80de80e70a1404d85fd0126020407e808500e60f24032c51f00c902162fe83cf04050206202833b00f30dcc1414063805e005c7d9861d0df60a1416186c5079a01cc168806280e70134161809b048208fc19c802d01fa0bd2031c09b0bfa18743628203101a110407e80aa805f013402b80171f66187437d8e6d00061bf4161809b0bfa1b142c582d1040610f41eb91cf0a3e021c01787950c7e016e41f859b1279015e02680171f66187437d82851cda000c37e82c3013617f43628f9f09f2040c1ea858b02663cd40f08203010e01dc03a840505ee024c2b087cb06ce0cec28f81cb0b4a47642de883f210609ac22c849c80a3157c6bd40178d62002e4228086800717f430e86c50016005c0018e730672080c22880588007002c1b386c50c3a005c1fb84b7095a17f42228003073e0ce419d83e50de6080c142830f08a219a426b83230931000e0268017096a12dc256800b06ce423430e82c30bfa45047648051000601ec02b909b201e016a02bc6570eb2202a001c0750005014600b9141095a154a001ce9722c20d9c16186c502c2018c028813f05ca016c001815100ad018e0b0836705860bbc84d81150a3e015c02dc7d70325015e02683f7088a0cfc8ad844f104607e413980559982150467b40518cda0b0c17b80510306050a028c04d06ce0b0c1a782c90fae09040e9819307be04b200bd08d010e147c549400b809a0b0c04d85fd0c3a1b1400b80510015005e026861d0586026c2fe86c5002e01463fc86b10712167c027c4cb02ad005e026861d1de217f43218647085e1b1400b8e731d923a5c7ee90950cda40d4170915b009e43dc1ef802d02a2229a00bc04d0c3a3bc42fe86430c8e10bc25b82c32476026c362839f00a20a2c00b8e0b03f640d4379804f108243dc1ef80870f1611bc1a28340809f013421782c30bfa0bd4179821f222e1e842de8f7f0c0604540e5802d07ee0b841208098802f19b40278e7e80170134161923b0c3a17f4005904d239e0d3405b91d9092e17a4864801705e6086c15b87a12126445c320400b80aa026c2fe861d0d8a0b8400586af07ad002e02686c50c3a17f41a2820308760b4417082c32476026c21f80570c0e18141e982b507ae03e437987cf202216f400580598f16021a02bc04d0bfa476486482f505e603e410d802d056e1e840e580730925015630e88111fba0254764866d212a3a5c7b48e73058648ec36280570a9e015202bc0951ed2425c84a82c30bfa119402ac04d092e47641f090c9081a0bd41ef884c809f17f436285531f1e3bc405682d1071609040278339014e3a5c232404f8d8a0b4411f804f13ea10a430e83371de217f402a86af0116119202ac2c301361b147878017092d014e30e8202809b24a442b4049801a0e8443d40178b6a47a2006c0450a9e18a4362800d017639e477a84ad0bfa0b440f080bf00921bf401880c70366013400b83710a160c640438d8d0aba3622026c00d1cf2153c77a80bf0d8a18a405d81e10bfa012437e8031018e00ac808804c809300342a78f5f0091013613f840a802f22641ba82f2801b153c0298017001a0d4429c4017809a014a006c0550a9e014c00b80450c521bf47af86f9073e0c644d9800d1bfa47648648d5503c6420a02ac0570089014e018805300aa0d5c494835480ab01548e5804500a6) (ReplayFast.packedGroup 6 0x30201ec0f9007a087417a4033846a01043308f990586010c02b86ff00de2a8c07d8327006501be16180eb01e221a202bc09b0bb6423436e86390a3a08fc11a808480830b0c04d823f0476218411a82410bc2176c363834500ae101417980df008201b484686dd011218e435090d5010e1474222809d0ed20ef4283827d109d01b637f875680af010c86485db0bc20c9c11286430dfe24a404440438586026c03a806f00ae022c2f48241047e08ec02f80650d6601b409780a7068a133c4348aa3222e03740a0804308120f448a784eb0329037611a80ee814f04bc161809b00be1acc120823f00ca08ec11a85e900de029c08082f301be0372080c12f0d6617a40378075013640748e980dd9546445c20483d109d6065a036c08b047608d402b806f020201b48e980dc80db022c11d82c3046a015c03682f282033dcc045c2c300ae423404580fd868e031628f8058811727f4161834d1c42015c03a86c70c42470c267807f0116031409e8115011e0a7431b8135040e13d2062c08b0c420bd409f808f053a18f4136813509ea29c4847408fa2b6023c0a584f481171884731862708ba18f414e407f85860d34710809b0d8e0a1c0d48dff0b821acc0e98105015d015e03782c301361b1c317863f0c7218d402b8141027e0be403f808b1c420d341fa82e100ee470c062829d035237fc0328fa480ef408c1d48f9b068e01da045c075046a08fc7d1865d0dfe115c36e407f813618d437f88b90db9015e31c807505861b1c20282f3027a045403f865d1f8a015c0d583f5046e01de78084f480af18d431c862f00ea01dc36380570116126c7d1910d09ea45748a48fe91012147434784fc80ff18d431786c7008218e431f809b0dfe1b7403f846108ae08fc7d140fb844a232207bc21704260bca078c2210c3503be16182f3073601b606f87568067003c402822900da470c20290d50065037e07590768067003c402822905860bcc8118033134a0d8c4ab406d801e20141148405058620247cf80ef01be38848d0806d09a903be1a68761047601b206fc00f100a08a4202834501f2037c8d2826d0ead03b62718387022d039684181c10706269a06ed09523420b0c84184c710c209e206cc5d5106103564528470819f14ac4044027a22a009a029c6c500a502d60888199101102ce1ba800306ed02a635384c1155e205436885bf0b863b6a050c0a100d22612050c0a10ff20dfa050c61d0dfa263c1bf86b10a9a39b44be91cb210613cc4bd407d8c1201f2033c6c300cd010e19c8042813b12b41f840818d0e155203fc6c70b0501b62f380a88063220c01840678c121722021c345014101061d583f680670bfc3fb402785e204640138ab301d900460408041045e0192007c033010e3c1c06a8dab084e01b40338ce5010e004468b800f1a0a03bc0218c7501661a6405a810f21ba135c2818db10e5a1ccc7a88407207e22c439287210f5236a41e08317197e44041ec83dd00fe111c067809d144e1e7c7c340d580ce004468b84e1016602d60078d050022345c34c870e816712840078d05239a134c6d8845701fa1b22036c06719ca004468b800f1a0a11cc03680b31b56138434c81e8816711cc0338ce50022345c0078d0501de31dc213848510de2c0c0938db10e7a1cac880853b197d01b60338087001e34140088d170a0610542838dab0e1e12145814067810e019c2ad8db280cf021c0338dab1e0e004468b84e122b603942448d33001e34140088d1702c636c438791cd08ae22ba033c087001e34140088d170922019c783915b01ca109c25c8db11a66115c0b191cd0e1d019e24880111a2e003c68280ef09ae13fc86b8da9021e1ccc3d48f0701ca109c89184b907821114033400f816634cc0088d1718ee36c40438f07001e32fc034852f0e723a9c83a806c808f011c04d90b6816742dc04d8db1008f1af428f400f816604a4307800e8023004401a8db28067035407d8cbe80230044019846b1b4a04fc1da90c91add00ce08080c08023037426b84ed1b56011c20a80f71a0a00cc0088d8f01b202d4278850f0f920c6c86940d99e0e1d5c31e83e2802304fc07b8d0509da36ac20a804709ae037408181610306063c6998da5058203c41da8f071ade036403d8da9239a36d400885b10f79040e0438f071e6e34cc40481651e6a3394010827081ef03dc27384ef18ee09bc08140dd81ba03540688daf197e3b846724103827a03dc0998101831e0c9207ecdf70a4903ee63b80dd01b603446d78d6f19ca43f4245860b08a609541408277218903b616382f281c3165c08240df8d8e1b0c1ba84e481b3088421580eb0035035e0b3817119a1034e2988437098213a2066c7c522f6269a064c629066d029e33080a6818f0abc1188578814b0b64052409f86320c744bd40898192031c1b48a6523860c34063809b06d217ec36e8a65011214744ea80c913a6184c38480cd06d205448e18f69212a0fe404285b5013d0336044814513a6031c04d83690bf61b74064867f0a3a1b0c1a282d1138d022606480c701360da453291c30586473c0058089013f420c34e89d91332078c04f895e8193031c04d8369117e2772063c0c7019229944c180cd108a2752066c69d0d0e0c740b084d7119a26647e982bb10521df43c287c51f923b4c35c870f03b6169c16d82dd23b6))) (q (q (ReplayFast.packedGroup 6 0x37fc7698147055901363f787890fd61dec1578a030d561b1c011840106f200bc0ed8dff1da646541b382ac805f127c253835106ce06dc2fc82ac800f0abc3108a030d56273c308802f009a136447890fb13f60d9c00382ac809b0abc31085ff046a1b1c0ed8dff0b2615e42d38477035d001e15d80230d56273c2b189f10666001c4ee402f855e188411a86c7073602f42008e7d009a00140ed8dff0ff600bc2c985a7035d01562d380230c7601741a88055232a06dc46a405d8b4e008c3448ee9019a206a02cc69d103620a47ac86d080af0aec9054001800208a202ac0010b11014e0008a2e80a30004439404f80021bfa023c00113dd00ee000896a806f00044d2402d8002276a015c001139900a600089c2804f000443b40258002147a011c001140900860008520803f00041bb401b86ce0052009c0130e46006c1cd839d0aae016200dc23b0c421b1c12685fd00d60d3c795801b00023c6c059915b055e090a00dc4450bfa1c8c310823b0d8e0934035834f003e0584139801b22b6015200dc0010bfa0bec3918621047612d4363824d00d63cac00f80bd009e006c321829b0472086408f81a906ee40ec2de401b80021c8c25b86210bfa01ac11d834f096a3cac17d86c7049a007c05e804f0036457c0b082af05120ddc04882cf05de0b941c78d5d1b42341c2f88d228037000411d86211d42066c44d82a303da0ddc00d809503e204f40d8401f914e000406240138c4217f423384690c8e20b41c640018026000400ec92912bd004e0008929011226a48d3822b002627744e9806913a2009c050809b05720e2433286fd0976271c3fc83351011004e04389290002274c044852d1352469c01489988023143478f4009873e0302000c00b0002009c156400180020ae400440018c120db4009860f0dfa000436180250042007403c80e30c620b84008400986da004c4fd860f0dfa000424683a91ed2056400f88b90011007e0658010801300041b6801313f61b0c30480bb00ca021c04d81fb091a187c28e8439006e007c10783e92016002200fc28d0d960292009c36d091a026c36180230026007430f85ad00fa456415c81fb003e1acc0e681cf04ae16f412888868027008c00086e30c1e1bf4009801105860562011c36d091a1b0c33684cb0992008c01680a30a39004e00086e30c1e1bf41b6809b0c121b0c0fd86b3017200440ac81c31ed208d401d825b0a2100462ab8013074e02d2004d05d04ba02da000c60f00121bf457d892900010026004860f06da18243619173046a1ad41048019056618c40438885071e0eec028400986da123400491cf00820544027851c8013177c218848d06da0044337866d0d361ac4020802b0872013c21e843b08aa174409887af089a0e940338047021200240a2852715f6168c419404781f2064a015c51d091900462468011087a1472008c6c306da1234008843b0a39008e0158023002100c604d8f6900c6473a014c39122fe376c3ef400d80620032013c0690182009c37e87f90905009e16780c1013e021c4c0869d0d0e011c53688071b8e1d94841802700a60e3c342852d00520c244ce4053859e03044c080870d3a011c53688071b8e009c3b290830726027c7458aa1001600a44cb402781da009c7e94047859e027c4c0869d0d0e169c029832b130e02ac38b8849036e017471e89a0805302340148e3b134627b41a882a5070e14b4023405392520224030404b86be0ab2023c15b0dc9010e1ab86811bb10106162860503920bcc10b84ce807b035c696816519c100ce3b3816b033900be1268836804f14b4419401f85e6089426740158586006400a8895211a1b1c0438a930d4a0d1c06a851a802b00640198027058603c400a811d099d005601382c3002a011c1a640158032423416182f3047606ec00f80e70b020054290402785860bd40788019013600bc30e923b007a0c9c80891d90c0e17fc01386411c1616f201ec2c305ea03c48e791d6805f0b0c17a80f1005e473c1a6823b23ad00be16182f501e222ec84680190d8e0d140178033211e0b4429040339526021a017c0190d4a021a00cc00b0586026c00c88bf000648ec2a383890d62132428d805f00e620ac1cc802f080a3e7c0198053088611fc2a484f480670b0c04d80190712000c35880730c3a151c0138399117e146c91d882b005e037c31a8756805f402c10e9011003612e42a480ce804f0b0c04d849b00b607243ce8604803300641618033069a010c363802704da465428981cd01d202647fe4027804e006430382c300660d3471080430bbe025c017840505e603e40e680af0752060403b81c92046100c53b402f99da0c9a013c0190bfe00cc363862f0c7e11dc2894019858600cc1a68e2100861b1c00c84b3096e009c1fa908f079613d40c08e80804f0064075807100864234193806c8033010c1618019005e00f401382f3099e432411288ee804f0064017803d058600cc1a680431d02023c71083a90a020b0c04d804b0ca20a7403d80f12192009a01ec6c7006609b4161834d1c42010c28083a91d02080c04780d901ee01fc267402f80324234161803301f900661618033069a3884363862f0c720fd400c91c3030201dc1cc40198d8e00cc161834d008618d41fa809b0dfe1b742308481096200bc07b803d0126071c00c40338066) (ReplayFast.packedGroup 5 0x14008908305b2001c04f8321009e006e0108d9e802300142398007065609cc04f8321009e03946d080ad075205840c4818f032234c468a8ce301e60344041860d21d5001606080050186013a002c0c1005e001c190809f18c231940438005013e0ab44cb802b10aa006c4e7838705761a8c3408043034641c4024877d0f8a1ccc2868081007e19d2002c02f000e0c8404f8c611b42319404382ad0022269c01189290a0a0014343801301ca02b44f8818f003a34543bf804100ad00460d18161055a1a7430a86e11052209c3c28707006600dc02880270576224c51583650d0e1ffc28280f5040a0042019c68100261b3a018c8090066011401e401b802600aa003c01b0bfe0d9c0038f650062013a003c01b046a0d9c71082af000e0e7c0274007846a0d9c710800707510026296800880931e143be86a91f92409402b404581fe4692021c01300b101060b0870e8073005c27d402f802e0e7c764402d870e20a441787850e161a7c1df81db054a39f2004c013001215fa00ec7dd104218b2009c00f06c20d8c1ab8351003a0ab404383f3013600b44b1895b1f2a20543e987f512c200bc00b854700e6004c404402f801e00741b082ad010e00b41b1895b12c60d444b680c108fa470c072402d86a200bc8e78017050a010402d80b080270514009401d801e00b400e8003005f013c00d401d86c60072016c3610559006629e80a8801f003c494802c801f021c00c80bf001e01840b08049239600e4241400f801e0e8c017401980c2261c00c89a6801f01840b0800f008900e6340800f132e034c4ce402f8c3a02fc29a8844801f0c6426d800e803300e44ce4013886a1452007c6a30d020d5c1bd82bf12ea25dc02187830f3612bc18383bf01ea049c0d182010e7e49643bb40099caa1c1c316400780123da2000c01f0002003a002c9a7000a001c31c8621055e014c00c40078c4208d4363800505a6269c00c844f08a2004a002c007000a269a003c1af055e188401791a2800b1b1c00c82d9000a001a017c8d900aa27fa00cc023138a17cc00c849f005e0d441b3877d055a206c4bc4019855e188436382d30bfe0134156809b06ce473c00c902d06b603840d7404d8bfe008c4e285f3055e188411a86c70d1a0d84366881b10421df43e2870b0aaa06dc2bc90fd08ee3a841bc921a800b0abc50186ab0ac608d401186bb0fd61fbc72a87070ef61e2402689f100ba001443a8161073605141a883671cfa173c15681db0d1a0aec18980570ffa0c2c260870e80bb280c363804d0fde1e243f5877b055e18843558809070a0174478825f13f6031c1a88367036e0204156405d83b6)) (q (ReplayFast.packedGroup 4 0xc0118087000a001c01d852d0012420c1538a9d105e1c2c01b804f07620d4400a40098002021c00282c3235a0e6c0a2803723420d4411d80010006008c29683871542134430980290e120e2c21885190cb60c640164005800e007c000803b00960ab40018023013e00dc1908397070e361c1cd90828007002c0608547001d000606080870002003c002800c8003000c36f804f0002002400780051072258434087f1102a371c3b2868513be420c0eb8dd6801b000c29980130032258c3f888151b8e2a844ce40098006135c004800f002603040b0801110b6217c4ce8005070e258c8cd83b1001a036c154922c802300440078009000a258a008c0c10012000c00883870d521fc440a8dc70eca288c3ba908313da02344e44011933a002600180870a5a030436f8013001217bc1c380e5119a265c7be854b241e2652006c3870bea004c3408fa10632466c40d83bf01b61f14755842322f5000e060800f002200340018980801b021c0088013001e006c02780390a8e003400b85270d6a0a147ef817d097620543e9801d137626f416a89b8803b3a7428289de8037003c01789808023003c0028013003e0094190809f1b15001e002800e8003003c0008005806a001c002801101620034064809f0642008400d8d9d0de2123c01840118d8e) (ReplayFast.packedGroup 0 0x182003c00080470002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25528 : (runProg 6 (evenMask 217) (s25528,get4 s25528 0) p25528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h44 h46 h60 h64 h78 h91 h96 h106 h109 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u12 := (R u44 (R u16 (R u4 Z564 4) 16) 44)
  have u80 := (R u16 Z758 16)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25528 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z4896 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6266,Z1803,Z1803⟩,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z180 1),Z4098,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,Z5207,Z1156,Z1156⟩,⟨Z2005,Z6594,Z2005,Z2005⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u65 Z427 65),(R Z4382 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z5498 u91 91),Z1349,Z1349⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7124 u46 46),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3319⟩,⟨⟨Z743,(R (R Z4788 u14 14) u78 78),Z743,Z743⟩,⟨(R u32 Z1557 32),Z5802,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R (R Z7684 u46 46) u64 64),Z2602,Z2602⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5004 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z6398 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z254 u14 14),Z4186,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1180,(R Z5251 u112 112),Z1180,Z1180⟩,⟨Z2030,(R Z6690 u46 46),Z2030,Z2030⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z493,(R Z4586 u106 106),Z493,Z493⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5557,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z7289 u46 46) u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3376⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1599,Z5986,Z1599,Z1599⟩,⟨Z2662,(R Z7731 u64 64),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3987 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5063 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R Z6478 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2906 120)⟩,⟨⟨Z327,Z4234,Z327,Z327⟩,⟨(R u57 Z1250 57),(R Z5333 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1484,(R (R Z5710 u106 106) u112 112),Z1484,Z1484⟩,⟨Z2416,(R Z7511 u64 64),Z2416,Z2416⟩,Z3430⟩,⟨⟨Z888,(R (R Z4843 u14 14) u78 78),Z888,Z888⟩,⟨Z1659,(R Z6086 u46 46),Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R Z7849 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R Z5131 u112 112),Z1118,Z1118⟩,⟨Z1966,(R Z6529 u64 64),Z1966,Z1966⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z361 68),Z4310,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R (R Z5444 u91 91) u106 106),Z1317,Z1317⟩,⟨(R u44 Z2198 44),Z6983,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3232 u64 64)⟩,⟨⟨Z705,(R (R Z4759 u14 14) u78 78),Z705,Z705⟩,⟨(R u32 Z1513 32),(R Z5759 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7637,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨Z932,(R (R (R Z4869 u14 14) u78 78) u112 112),Z932,Z932⟩,⟨Z1750,Z6178,Z1750,Z1750⟩,(R u117 Z2745 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z4920,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z6286,Z1814,Z1814⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z206 65),Z4127,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z5217 u91 91),Z1161,Z1161⟩,⟨Z2012,Z6618,Z2012,Z2012⟩,(R u57 Z2951 57)⟩,⟨⟨Z436,Z4418,Z436,Z436⟩,⟨Z1364,Z5523,Z1364,Z1364⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z7184 u46 46),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3337⟩,⟨⟨Z747,(R (R (R Z4792 u14 14) u78 78) u112 112),Z747,Z747⟩,⟨(R u32 Z1561 32),(R (R Z5821 u109 109) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2610,Z7691,Z2610,Z2610⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z5014 u106 106) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z6414,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z276 u78 78),Z4197,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1193 32),(R Z5276 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2055 u56 56),Z6702,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z517 u12 12),(R (R Z4624 u109 109) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5570 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2402,(R Z7342 u64 64),Z2402,Z2402⟩,Z3385⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6002,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u60 Z2668 60),(R Z7747 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z5072,Z1088,Z1088⟩,⟨Z1937,(R Z6491 u64 64),Z1937,Z1937⟩,(R u120 Z2910 120)⟩,⟨⟨Z332,Z4258,Z332,Z332⟩,⟨(R u121 Z1279 121),(R (R Z5375 u106 106) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3158⟩,⟨⟨Z618,(R (R (R Z4743 u14 14) u78 78) u109 109),Z618,Z618⟩,⟨Z1496,Z5719,Z1496,Z1496⟩,⟨Z2444,(R Z7530 u64 64),Z2444,Z2444⟩,Z3446⟩,⟨⟨Z895,(R (R (R Z4851 u14 14) u78 78) u109 109),Z895,Z895⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2728 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4027 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z5155 u106 106),Z1124,Z1124⟩,⟨Z1972,Z6538,Z1972,Z1972⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4330 u91 91) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R (R Z5464 u91 91) u106 106),Z1328,Z1328⟩,⟨Z2230,(R Z7008 u64 64),Z2230,Z2230⟩,Z3237⟩,⟨⟨(R u16 Z709 16),(R (R Z4763 u14 14) u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1533,(R (R Z5766 u106 106) u109 109),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7644,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨Z941,(R (R Z4875 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2751 117),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z4951,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z6362,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z213 65),Z4146,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,Z5224,Z1167,Z1167⟩,⟨Z2021,(R Z6638 u46 46),Z2021,Z2021⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z464 u12 12),(R Z4554 u106 106),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1394,(R Z5542 u106 106),Z1394,Z1394⟩,⟨(R Z2316 u46 46),(R Z7237 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨Z751,(R (R Z4798 u14 14) u78 78),Z751,Z751⟩,⟨Z1566,(R Z5852 u112 112),Z1566,Z1566⟩,⟨Z2634,(R Z7701 u46 46),Z2634,Z2634⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3939,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5030 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z6434 u46 46),Z1871,Z1871⟩,(R u120 Z2894 120)⟩,⟨⟨Z281,Z4210,Z281,Z281⟩,⟨(R u120 Z1215 120),(R Z5293 u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2062 120),Z6818,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z3037 121)⟩,⟨⟨Z532,(R Z4672 u112 112),Z532,Z532⟩,⟨Z1469,Z5586,Z1469,Z1469⟩,⟨Z2406,(R Z7352 u64 64),Z2406,Z2406⟩,Z3415⟩,⟨⟨(R u65 Z851 65),(R (R Z4820 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),Z6022,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2681 60),(R (R Z7765 u46 46) u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3996 u14 14) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,(R (R Z5095 u91 91) u112 112),Z1100,Z1100⟩,⟨Z1952,Z6498,Z1952,Z1952⟩,(R u57 Z2918 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4278,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1299,(R Z5398 u112 112),Z1299,Z1299⟩,⟨(R u44 Z2140 44),Z6921,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z637,(R (R Z4749 u14 14) u78 78),Z637,Z637⟩,⟨Z1500,(R Z5731 u109 109),Z1500,Z1500⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7584 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3472⟩,⟨⟨Z911,(R (R (R Z4859 u14 14) u78 78) u106 106),Z911,Z911⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,(R u53 Z2735 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4032 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,(R (R Z5165 u109 109) u112 112),Z1128,Z1128⟩,⟨Z1976,Z6562,Z1976,Z1976⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4344 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,(R (R Z5471 u91 91) u106 106),Z1335,Z1335⟩,⟨Z2235,(R Z7026 u64 64),Z2235,Z2235⟩,Z3247⟩,⟨⟨(R u16 Z713 16),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1548 u96 96),(R Z5781 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,(R Z7656 u46 46),Z2560,Z2560⟩,Z3540⟩,⟨⟨Z956,(R (R (R Z4882 u14 14) u78 78) u109 109),Z956,Z956⟩,⟨Z1782,Z6226,Z1782,Z1782⟩,(R u53 Z2760 53),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4969 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z6378,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2822 53)⟩,⟨⟨Z225,(R Z4163 u112 112),Z225,Z225⟩,⟨Z1176,(R Z5228 u112 112),Z1176,Z1176⟩,⟨Z2026,(R Z6658 u46 46),Z2026,Z2026⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4566 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5549 u106 106),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2321,(R Z7261 u46 46),Z2321,Z2321⟩,Z3359⟩,⟨⟨(R Z755 u80 80),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1571,Z5966,Z1571,Z1571⟩,⟨Z2649,(R Z7717 u64 64),Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3982 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5041 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6450,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2902 120)⟩,⟨⟨Z303,(R Z4222 u109 109),Z303,Z303⟩,⟨Z1235,(R Z5318 u91 91),Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z6829,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z544 u91 91),Z4706,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1475,(R Z5687 u112 112),Z1475,Z1475⟩,⟨Z2411,(R Z7392 u46 46),Z2411,Z2411⟩,Z3424⟩,⟨⟨Z879,(R (R Z4838 u14 14) u78 78),Z879,Z879⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6058,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u120 Z2704 120),(R (R Z7793 u46 46) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4016 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,Z5106,Z1113,Z1113⟩,⟨Z1962,(R Z6517 u46 46),Z1962,Z1962⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z347 4),(R Z4287 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,(R (R Z5423 u91 91) u109 109),Z1310,Z1310⟩,⟨(R u44 Z2190 44),(R Z6931 u64 64),(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3205⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4754 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1505,(R (R Z5753 u106 106) u109 109),Z1505,Z1505⟩,⟨(R u44 Z2459 44),(R Z7627 u46 46),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3493⟩,⟨⟨Z916,(R (R (R Z4863 u14 14) u78 78) u106 106),Z916,Z916⟩,⟨Z1734,Z6158,Z1734,Z1734⟩,(R u117 Z2740 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4045 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R Z5176 u112 112),Z1137,Z1137⟩,⟨Z1986,Z6570,Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R (R Z5488 u91 91) u112 112),Z1339,Z1339⟩,⟨(R Z2239 u108 108),(R Z7035 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3261⟩,⟨⟨Z717,(R (R Z4783 u14 14) u78 78),Z717,Z717⟩,⟨Z1553,(R Z5795 u109 109),Z1553,Z1553⟩,⟨Z2585,(R Z7672 u64 64),Z2585,Z2585⟩,Z3563⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4888 u14 14) u78 78) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,Z6249,Z1790,Z1790⟩,(R u120 (R u117 Z2780 117) 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3841,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z4897 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6270,Z1805,Z1805⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z186 1),Z4118,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,(R Z5208 u91 91),Z1157,Z1157⟩,⟨Z2007,Z6602,Z2007,Z2007⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u65 Z428 65),(R Z4390 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5501 u91 91),Z1358,Z1358⟩,⟨(R u44 Z2247 44),(R Z7127 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3323⟩,⟨⟨Z744,(R (R (R Z4789 u14 14) u78 78) u106 106),Z744,Z744⟩,⟨(R u32 Z1558 32),Z5806,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2607,(R Z7686 u64 64),Z2607,Z2607⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5005 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6402,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,(R u117 Z2843 117)⟩,⟨⟨Z264,Z4188,Z264,Z264⟩,⟨Z1181,(R Z5258 u106 106),Z1181,Z1181⟩,⟨Z2032,(R Z6694 u46 46),Z2032,Z2032⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z512,(R Z4596 u112 112),Z512,Z512⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5559 u109 109) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z7291 u64 64),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3378⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5990,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2663,(R Z7732 u64 64),Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3988 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5064,Z1070,Z1070⟩,⟨(R Z1919 u109 109),Z6486,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u120 Z2907 120)⟩,⟨⟨Z328,Z4250,Z328,Z328⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z6900 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R Z4737 u14 14) u78 78),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1485,(R Z5715 u106 106),Z1485,Z1485⟩,⟨Z2417,Z7512,Z2417,Z2417⟩,Z3441⟩,⟨⟨Z889,(R (R Z4847 u14 14) u78 78),Z889,Z889⟩,⟨(R u1 Z1663 1),Z6094,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R (R Z7850 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,Z5136,Z1119,Z1119⟩,⟨Z1968,(R Z6530 u64 64),Z1968,Z1968⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z366 68),(R Z4314 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R (R Z5447 u91 91) u112 112),Z1319,Z1319⟩,⟨Z2207,(R Z6991 u64 64),Z2207,Z2207⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z706 16),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1515 32),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7639 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨Z935,(R (R Z4870 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1760 u106 106),Z6182,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2747 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z4936,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z207 65),(R Z4130 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R Z5220 u91 91),Z1163,Z1163⟩,⟨Z2013,Z6622,Z2013,Z2013⟩,(R u57 Z2952 57)⟩,⟨⟨Z440,(R Z4474 u106 106),Z440,Z440⟩,⟨Z1365,(R Z5525 u112 112),Z1365,Z1365⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7185,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3339⟩,⟨⟨Z748,(R (R Z4793 u14 14) u78 78),Z748,Z748⟩,⟨(R u32 Z1562 32),(R (R Z5822 u109 109) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2611,(R Z7693 u46 46),Z2611,Z2611⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R Z5016 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z6418,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2847 117)⟩,⟨⟨Z277,Z4198,Z277,Z277⟩,⟨(R u32 Z1196 32),(R Z5278 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2056 u56 56),(R Z6706 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z518 u12 12),(R Z4650 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1447,Z5572,Z1447,Z1447⟩,⟨Z2403,Z7343,Z2403,Z2403⟩,Z3386⟩,⟨⟨(R u65 Z843 65),(R (R Z4817 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1607 32),Z6006,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2670,(R Z7753 u64 64),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z5077,Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z6492 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 Z2911 120)⟩,⟨⟨Z333,Z4270,Z333,Z333⟩,⟨(R u121 Z1280 121),(R Z5383 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z6913 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z619,(R (R (R Z4744 u14 14) u78 78) u112 112),Z619,Z619⟩,⟨Z1497,Z5724,Z1497,Z1497⟩,⟨Z2445,Z7567,Z2445,Z2445⟩,Z3469⟩,⟨⟨Z899,(R (R (R Z4852 u14 14) u78 78) u112 112),Z899,Z899⟩,⟨(R u65 Z1698 65),Z6118,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2729 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4028 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R Z5156 u106 106),Z1125,Z1125⟩,⟨Z1973,Z6542,Z1973,Z1973⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z379 68),(R Z4334 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1329,Z1329⟩,⟨Z2232,(R Z7015 u64 64),Z2232,Z2232⟩,Z3243⟩,⟨⟨(R u16 Z710 16),(R (R Z4766 u14 14) u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1535,(R (R Z5768 u106 106) u112 112),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7646,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3536⟩,⟨⟨Z942,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z942,Z942⟩,⟨(R Z1764 u106 106),Z6210,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2752 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R Z4956 u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6366,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z214 65),(R Z4150 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R Z5225 u106 106),Z1169,Z1169⟩,⟨Z2022,Z6642,Z2022,Z2022⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z4561 u106 106) u112 112),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u32 Z1395 32),(R (R Z5543 u106 106) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2318 u46 46),Z7239,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4799 u14 14) u78 78) u91 91),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1567,Z5954,Z1567,Z1567⟩,⟨Z2635,(R Z7704 u64 64),Z2635,Z2635⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3947 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5036 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z6438,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2895 120)⟩,⟨⟨Z289,(R Z4213 u106 106),Z289,Z289⟩,⟨(R u120 Z1218 120),(R Z5296 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2066 120),Z6819,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z540 u91 91),Z4674,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1470,(R (R Z5665 u106 106) u112 112),Z1470,Z1470⟩,⟨Z2407,(R Z7361 u64 64),Z2407,Z2407⟩,Z3417⟩,⟨⟨(R u65 Z854 65),(R (R Z4821 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6026 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2689 u56 56),(R Z7767 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4002 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1103,(R Z5101 u91 91),Z1103,Z1103⟩,⟨Z1954,Z6502,Z1954,Z1954⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z341 4),(R Z4282 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R Z5401 u112 112),Z1300,Z1300⟩,⟨(R u44 Z2151 44),Z6923,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3183 u46 46)⟩,⟨⟨Z639,(R (R Z4750 u14 14) u78 78),Z639,Z639⟩,⟨(R u32 Z1501 32),(R Z5732 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z7586,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3475⟩,⟨⟨Z913,(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),Z913,Z913⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,(R u53 Z2736 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4041 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z5170 u109 109),Z1129,Z1129⟩,⟨Z1977,(R Z6566 u64 64),Z1977,Z1977⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),(R Z4346 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R (R Z5472 u91 91) u106 106),Z1336,Z1336⟩,⟨(R Z2236 u108 108),(R Z7031 u46 46),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3256⟩,⟨⟨(R u16 Z714 16),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5782 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2576,(R Z7659 u64 64),Z2576,Z2576⟩,Z3545⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4883 u14 14) u78 78) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,Z6238,Z1787,Z1787⟩,(R u53 Z2761 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4978,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u44 (R u4 Z1833 4) 44),(R Z6386 u46 46),(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z228,Z4166,Z228,Z228⟩,⟨Z1177,Z5230,Z1177,Z1177⟩,⟨Z2027,Z6662,Z2027,Z2027⟩,Z2999⟩,⟨⟨(R Z490 u106 106),(R Z4567 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1405 32),(R Z5550 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),(R Z7264 u64 64),(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,Z3372⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4804 u14 14) u78 78) u91 91),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1593,Z5974,Z1593,Z1593⟩,⟨Z2659,(R Z7719 u46 46),Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3984 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6454,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2903 120)⟩,⟨⟨Z316,(R Z4226 u112 112),Z316,Z316⟩,⟨(R u57 Z1239 57),(R (R Z5319 u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z545 u91 91),Z4730,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1476,(R Z5688 u112 112),Z1476,Z1476⟩,⟨Z2412,(R (R Z7394 u46 46) u64 64),Z2412,Z2412⟩,Z3425⟩,⟨⟨Z882,(R (R Z4840 u14 14) u78 78),Z882,Z882⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6062,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u120 Z2705 120),(R Z7837 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3686⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u12 12),(R (R (R Z4017 u14 14) u78 78) u109 109),(R (R u4 Z158 4) u12 12),(R (R u4 Z158 4) u12 12)⟩,⟨Z1114,(R Z5108 u112 112),Z1114,Z1114⟩,⟨Z1963,(R Z6518 u46 46),Z1963,Z1963⟩,(R u57 Z2928 57)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4291,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1311,(R (R Z5424 u91 91) u112 112),Z1311,Z1311⟩,⟨(R u44 Z2193 44),(R Z6958 u64 64),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3206⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4756 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1507,(R (R Z5754 u106 106) u112 112),Z1507,Z1507⟩,⟨(R u44 (R u16 Z2461 16) 44),(R Z7628 u46 46),(R u44 (R u16 Z2461 16) 44),(R u44 (R u16 Z2461 16) 44)⟩,Z3495⟩,⟨⟨Z917,(R (R (R Z4866 u14 14) u78 78) u106 106),Z917,Z917⟩,⟨Z1735,Z6162,Z1735,Z1735⟩,(R u117 Z2741 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4048 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R Z5177 u112 112),Z1146,Z1146⟩,⟨Z1995,Z6578,Z1995,Z1995⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5489 u91 91) u112 112),Z1340,Z1340⟩,⟨(R Z2240 u108 108),(R Z7036 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3263⟩,⟨⟨Z718,(R (R (R Z4784 u14 14) u78 78) u91 91),Z718,Z718⟩,⟨(R u32 Z1554 32),(R Z5796 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2599,Z7675,Z2599,Z2599⟩,Z3564⟩,⟨⟨(R Z969 u91 91),(R (R Z4889 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1796,Z6254,Z1796,Z1796⟩,(R u120 (R u117 Z2781 117) 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z4903 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z6278 u46 46),Z1808,Z1808⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z188 1),Z4122,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1158,(R (R Z5212 u91 91) u106 106),Z1158,Z1158⟩,⟨Z2008,Z6606,Z2008,Z2008⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u65 Z430 65),Z4398,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5502 u91 91),Z1361,Z1361⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7136 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3327⟩,⟨⟨Z745,(R (R Z4790 u14 14) u78 78),Z745,Z745⟩,⟨(R u32 Z1559 32),(R (R Z5817 u109 109) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2608,(R Z7687 u64 64),Z2608,Z2608⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z5012 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z6406,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2844 117)⟩,⟨⟨Z270,Z4190,Z270,Z270⟩,⟨Z1182,(R Z5261 u112 112),Z1182,Z1182⟩,⟨Z2035,(R (R Z6697 u46 46) u64 64),Z2035,Z2035⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z514 u12 12),Z4598,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5566 u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z7332,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3382⟩,⟨⟨(R u16 (R (R Z780 u12 12) u14 14) 16),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u16 (R (R Z780 u12 12) u14 14) 16),(R u16 (R (R Z780 u12 12) u14 14) 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5994,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2665,(R Z7740 u64 64),Z2665,Z2665⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z5066 u112 112),Z1076,Z1076⟩,⟨Z1924,(R Z6489 u64 64),Z1924,Z1924⟩,(R u120 Z2908 120)⟩,⟨⟨Z329,Z4252,Z329,Z329⟩,⟨(R u121 Z1270 121),(R Z5356 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),Z6901,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z599,(R (R Z4740 u14 14) u78 78),Z599,Z599⟩,⟨Z1487,(R Z5717 u109 109),Z1487,Z1487⟩,⟨Z2418,(R Z7518 u46 46),Z2418,Z2418⟩,Z3443⟩,⟨⟨Z890,(R (R Z4848 u14 14) u78 78),Z890,Z890⟩,⟨(R u65 Z1689 65),(R Z6098 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2725 53),Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R Z5138 u106 106),Z1121,Z1121⟩,⟨Z1970,(R Z6531 u64 64),Z1970,Z1970⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z367 68),(R Z4322 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5454 u91 91) u106 106),Z1325,Z1325⟩,⟨Z2226,(R Z7000 u64 64),Z2226,Z2226⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z707 16),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1518,(R (R Z5762 u106 106) u109 109),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7641,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3528⟩,⟨⟨Z938,(R (R Z4871 u14 14) u78 78),Z938,Z938⟩,⟨Z1761,Z6190,Z1761,Z1761⟩,(R u117 Z2748 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z4945 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z6354,Z1816,Z1816⟩,Z2806⟩,⟨⟨(R u65 Z208 65),Z4134,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R Z5221 u91 91),Z1165,Z1165⟩,⟨Z2016,(R Z6626 u64 64),Z2016,Z2016⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4490,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1366,(R Z5532 u106 106),Z1366,Z1366⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7187 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3341⟩,⟨⟨Z749,(R (R Z4794 u14 14) u78 78),Z749,Z749⟩,⟨(R u32 Z1563 32),(R Z5823 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2613,Z7694,Z2613,Z2613⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z5019 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z279 u78 78),Z4199,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1205 u56 56),(R (R Z5285 u109 109) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),(R Z6710 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3015 57)⟩,⟨⟨Z520,(R Z4651 u112 112),Z520,Z520⟩,⟨Z1450,Z5576,Z1450,Z1450⟩,⟨Z2404,Z7344,Z2404,Z2404⟩,Z3412⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1608 32),(R Z6014 u46 46),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u60 Z2675 60),Z7756,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3993 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5081 u112 112),Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z6493,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2914 57)⟩,⟨⟨Z334,(R Z4274 u106 106),Z334,Z334⟩,⟨(R Z1282 u91 91),(R (R Z5390 u109 109) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6914,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z620 u14 14),(R (R Z4745 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1498,(R (R Z5725 u109 109) u112 112),Z1498,Z1498⟩,⟨Z2446,Z7576,Z2446,Z2446⟩,Z3470⟩,⟨⟨Z901,(R (R Z4857 u14 14) u78 78),Z901,Z901⟩,⟨(R u65 Z1700 65),Z6122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2731 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4030 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R Z5158 u112 112),Z1126,Z1126⟩,⟨Z1974,Z6546,Z1974,Z1974⟩,(R u121 Z2937 121)⟩,⟨⟨Z387,(R (R Z4338 u91 91) u109 109),Z387,Z387⟩,⟨Z1330,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1330,Z1330⟩,⟨Z2233,(R Z7021 u64 64),Z2233,Z2233⟩,Z3244⟩,⟨⟨(R u16 Z711 16),(R (R Z4767 u14 14) u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1544,(R (R Z5769 u106 106) u112 112),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7648 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3538⟩,⟨⟨Z944,(R (R (R Z4878 u14 14) u78 78) u109 109),Z944,Z944⟩,⟨Z1765,(R Z6218 u46 46),Z1765,Z1765⟩,(R u53 Z2758 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6370,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z218 65),(R Z4158 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,Z5226,Z1172,Z1172⟩,⟨Z2023,Z6646,Z2023,Z2023⟩,(R u121 Z2977 121)⟩,⟨⟨Z469,(R (R Z4562 u106 106) u112 112),Z469,Z469⟩,⟨(R u60 Z1398 60),(R (R Z5544 u106 106) u112 112),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2319 u46 46),(R Z7247 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1568,Z5958,Z1568,Z1568⟩,⟨Z2646,(R Z7708 u46 46),Z2646,Z2646⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3977 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5037 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z6442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2899 120)⟩,⟨⟨Z301,(R Z4214 u106 106),Z301,Z301⟩,⟨(R u120 Z1221 120),Z5298,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2068 120),Z6821,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z541,Z4690,Z541,Z541⟩,⟨Z1471,(R Z5670 u106 106),Z1471,Z1471⟩,⟨Z2409,(R Z7366 u46 46),Z2409,Z2409⟩,Z3420⟩,⟨⟨Z859,(R (R Z4824 u14 14) u78 78),Z859,Z859⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6050,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u120 Z2693 120),(R Z7768 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4007 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,Z5103,Z1105,Z1105⟩,⟨Z1959,Z6506,Z1959,Z1959⟩,(R u57 Z2921 57)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4285 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1302,(R Z5402 u112 112),Z1302,Z1302⟩,⟨(R Z2161 u46 46),(R Z6928 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3196⟩,⟨⟨(R Z646 u78 78),(R (R Z4752 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1502 32),(R Z5733 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7587 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3488⟩,⟨⟨Z914,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z914,Z914⟩,⟨Z1718,Z6142,Z1718,Z1718⟩,(R u117 Z2737 117),Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4042 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,(R Z5172 u112 112),Z1134,Z1134⟩,⟨Z1982,(R Z6567 u64 64),Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z402 1),(R Z4350 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1337,(R (R Z5474 u91 91) u112 112),Z1337,Z1337⟩,⟨(R Z2237 u108 108),(R Z7032 u46 46),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3258⟩,⟨⟨(R u16 Z715 16),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5789 u109 109) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,(R Z7663 u46 46),Z2581,Z2581⟩,Z3548⟩,⟨⟨Z966,(R (R (R Z4884 u14 14) u78 78) u112 112),Z966,Z966⟩,⟨Z1788,Z6242,Z1788,Z1788⟩,(R u53 Z2762 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z4995 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z6390,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R Z249 u14 14),Z4181,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1178,Z5233,Z1178,Z1178⟩,⟨Z2028,Z6666,Z2028,Z2028⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4570 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5552 u112 112),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),Z7280,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,Z3373⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1594,Z5978,Z1594,Z1594⟩,⟨Z2660,(R Z7727 u46 46),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3985 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z5046,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),Z6462,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u120 Z2904 120)⟩,⟨⟨Z321,(R Z4228 u112 112),Z321,Z321⟩,⟨(R u57 Z1242 57),(R (R Z5320 u91 91) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6838 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4733 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R Z5691 u112 112),Z1479,Z1479⟩,⟨Z2413,Z7501,Z2413,Z2413⟩,Z3427⟩,⟨⟨Z885,(R (R (R Z4841 u14 14) u78 78) u109 109),Z885,Z885⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6070,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R Z2716 u124 124),(R (R Z7839 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,Z5113,Z1115,Z1115⟩,⟨Z1964,(R Z6519 u46 46),Z1964,Z1964⟩,(R u57 Z2929 57)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4294,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1312,(R Z5426 u91 91),Z1312,Z1312⟩,⟨(R u44 Z2194 44),(R Z6970 u64 64),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3209⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4757 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1509,(R Z5755 u106 106),Z1509,Z1509⟩,⟨(R u16 Z2463 16),(R Z7631 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3498⟩,⟨⟨Z922,(R (R (R Z4867 u14 14) u78 78) u106 106),Z922,Z922⟩,⟨Z1736,(R Z6166 u64 64),Z1736,Z1736⟩,(R u117 Z2742 117),Z3741⟩⟩,⟨⟨⟨Z175,(R Z4081 u106 106),Z175,Z175⟩,⟨Z1151,Z5185,Z1151,Z1151⟩,⟨Z2001,(R Z6586 u46 46),Z2001,Z2001⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z422 65),Z4374,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R (R Z5492 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2241,(R Z7117 u64 64),Z2241,Z2241⟩,(R u120 Z3292 120)⟩,⟨⟨Z723,(R (R Z4785 u14 14) u78 78),Z723,Z723⟩,⟨(R u32 Z1555 32),(R Z5797 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2600,(R Z7677 u64 64),Z2600,Z2600⟩,Z3566⟩,⟨⟨Z970,(R (R Z4892 u14 14) u78 78),Z970,Z970⟩,⟨Z1799,Z6258,Z1799,Z1799⟩,(R u120 (R u117 Z2782 117) 120),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z4914 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z6282,Z1813,Z1813⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z202 65),Z4125,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R (R Z5215 u91 91) u112 112),Z1160,Z1160⟩,⟨Z2010,(R Z6614 u46 46),Z2010,Z2010⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5508 u91 91),Z1363,Z1363⟩,⟨(R u44 Z2253 44),(R Z7171 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3331⟩,⟨⟨Z746,(R (R (R Z4791 u14 14) u78 78) u109 109),Z746,Z746⟩,⟨(R u32 Z1560 32),(R (R Z5818 u109 109) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2609,Z7688,Z2609,Z2609⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5013 u106 106) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z6410,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z275 u78 78),(R Z4194 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1184 32),(R Z5275 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2052,(R (R Z6698 u46 46) u64 64),Z2052,Z2052⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z515 u12 12),Z4599,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5567 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2401,Z7333,Z2401,Z2401⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5998,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2666,(R Z7744 u46 46),Z2666,Z2666⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z5071,Z1087,Z1087⟩,⟨Z1931,(R Z6490 u64 64),Z1931,Z1931⟩,(R u120 Z2909 120)⟩,⟨⟨Z330,(R Z4254 u91 91),Z330,Z330⟩,⟨(R u121 Z1271 121),(R Z5366 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2105,Z6904,Z2105,Z2105⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z615,(R (R (R Z4741 u14 14) u78 78) u106 106),Z615,Z615⟩,⟨Z1495,(R Z5718 u112 112),Z1495,Z1495⟩,⟨Z2421,(R Z7521 u64 64),Z2421,Z2421⟩,Z3445⟩,⟨⟨Z892,(R (R (R Z4849 u14 14) u78 78) u106 106),Z892,Z892⟩,⟨(R u65 Z1692 65),(R Z6100 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2726 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4026 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R Z5141 u112 112),Z1123,Z1123⟩,⟨Z1971,Z6534,Z1971,Z1971⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z372 68),(R Z4326 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R (R Z5457 u91 91) u112 112),Z1326,Z1326⟩,⟨Z2228,Z7006,Z2228,Z2228⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z708 16),(R (R Z4762 u14 14) u78 78),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1531,(R (R Z5763 u106 106) u109 109),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨Z940,(R (R Z4874 u14 14) u78 78),Z940,Z940⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2750 117),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z4946,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z212 65),Z4142,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,Z5223,Z1166,Z1166⟩,⟨Z2018,Z6630,Z2018,Z2018⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4528 u112 112),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1367,Z5541,Z1367,Z1367⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7226 u64 64),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3351⟩,⟨⟨Z750,(R (R Z4797 u14 14) u78 78),Z750,Z750⟩,⟨Z1565,(R Z5841 u112 112),Z1565,Z1565⟩,⟨Z2623,(R Z7696 u64 64),Z2623,Z2623⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u53 Z1043 53),(R (R Z5029 u109 109) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z6426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2893 120)⟩,⟨⟨(R Z280 u78 78),Z4206,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),(R Z5290 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2060,(R Z6805 u64 64),Z2060,Z2060⟩,(R u121 Z3036 121)⟩,⟨⟨Z526,(R Z4656 u112 112),Z526,Z526⟩,⟨Z1453,Z5579,Z1453,Z1453⟩,⟨Z2405,(R Z7349 u46 46),Z2405,Z2405⟩,Z3413⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6018,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u60 Z2680 60),(R Z7758 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3994 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5090 u91 91),Z1098,Z1098⟩,⟨Z1951,Z6494,Z1951,Z1951⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z335 4),(R Z4275 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5397 u112 112),Z1288,Z1288⟩,⟨(R u44 Z2138 44),(R Z6916 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z621 u14 14),(R (R Z4746 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1499,(R Z5730 u109 109),Z1499,Z1499⟩,⟨Z2447,(R Z7577 u64 64),Z2447,Z2447⟩,Z3471⟩,⟨⟨Z908,(R (R Z4858 u14 14) u78 78),Z908,Z908⟩,⟨(R u65 Z1703 65),Z6126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2732 53),Z3730⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4031 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,Z5163,Z1127,Z1127⟩,⟨Z1975,Z6558,Z1975,Z1975⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4342 u91 91) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R (R Z5468 u91 91) u106 106),Z1331,Z1331⟩,⟨Z2234,Z7024,Z2234,Z2234⟩,Z3246⟩,⟨⟨(R u16 Z712 16),(R (R Z4768 u14 14) u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5772 u106 106) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3539⟩,⟨⟨Z947,(R (R (R Z4881 u14 14) u78 78) u109 109),Z947,Z947⟩,⟨Z1770,Z6222,Z1770,Z1770⟩,(R u53 Z2759 53),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4965 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z6374,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z219 65),(R Z4161 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1174,(R Z5227 u109 109),Z1174,Z1174⟩,⟨Z2024,(R Z6650 u64 64),Z2024,Z2024⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z4563 u106 106) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1399 32),(R Z5546 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2320 u46 46),(R Z7256 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1569,Z5962,Z1569,Z1569⟩,⟨Z2648,(R Z7711 u64 64),Z2648,Z2648⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3978 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5040 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R Z6446 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 Z2901 120)⟩,⟨⟨Z302,(R Z4215 u106 106),Z302,Z302⟩,⟨(R Z1229 u96 96),Z5302,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2072 120),(R Z6828 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R Z543 u91 91),Z4692,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,(R (R Z5680 u109 109) u112 112),Z1473,Z1473⟩,⟨Z2410,Z7367,Z2410,Z2410⟩,Z3422⟩,⟨⟨Z864,(R (R Z4825 u14 14) u78 78),Z864,Z864⟩,⟨(R u32 Z1617 32),Z6054,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u120 Z2699 120),(R Z7791 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R Z5105 u106 106),Z1108,Z1108⟩,⟨Z1961,Z6510,Z1961,Z1961⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z346 4),(R Z4286 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R (R Z5421 u91 91) u106 106),Z1305,Z1305⟩,⟨Z2189,Z6929,Z2189,Z2189⟩,Z3200⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4753 u14 14) u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1504 32),(R Z5737 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7604 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3489⟩,⟨⟨Z915,(R (R (R Z4862 u14 14) u78 78) u106 106),Z915,Z915⟩,⟨Z1729,Z6146,Z1729,Z1729⟩,(R u117 Z2738 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4043 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R Z5173 u112 112),Z1135,Z1135⟩,⟨Z1984,(R Z6568 u64 64),Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R Z4362 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1338,Z1338⟩,⟨(R Z2238 u108 108),(R (R Z7033 u46 46) u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3259⟩,⟨⟨Z716,(R (R Z4782 u14 14) u78 78),Z716,Z716⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5790 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2582,(R Z7666 u64 64),Z2582,Z2582⟩,Z3550⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4887 u14 14) u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,Z6246,Z1789,Z1789⟩,(R u53 Z2763 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z5002 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6394,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R Z250 u14 14),Z4182,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1179,Z5234,Z1179,Z1179⟩,⟨Z2029,(R Z6670 u64 64),Z2029,Z2029⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4582 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5553,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R Z7287 u46 46),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,Z3375⟩,⟨⟨(R u16 Z767 16),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1595,Z5982,Z1595,Z1595⟩,⟨Z2661,(R (R Z7729 u46 46) u64 64),Z2661,Z2661⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3986 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5057,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z6470,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2905 120)⟩,⟨⟨Z322,Z4230,Z322,Z322⟩,⟨(R u57 Z1248 57),(R Z5326 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6847 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4735 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R (R Z5709 u106 106) u109 109),Z1481,Z1481⟩,⟨Z2415,Z7504,Z2415,Z2415⟩,Z3428⟩,⟨⟨Z887,(R (R (R Z4842 u14 14) u78 78) u112 112),Z887,Z887⟩,⟨(R (R u32 Z1628 32) u64 64),Z6078,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7841 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,Z5114,Z1116,Z1116⟩,⟨Z1965,Z6526,Z1965,Z1965⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z353 4),Z4306,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R Z5430 u91 91),Z1316,Z1316⟩,⟨(R u44 Z2196 44),(R Z6981 u64 64),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3211⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4758 u14 14) u78 78) u106 106),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1511 32),(R Z5756 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u44 (R u16 Z2472 16) 44),Z7635,(R u44 (R u16 Z2472 16) 44),(R u44 (R u16 Z2472 16) 44)⟩,Z3500⟩,⟨⟨Z928,(R (R (R Z4868 u14 14) u78 78) u109 109),Z928,Z928⟩,⟨Z1744,Z6170,Z1744,Z1744⟩,(R u117 Z2744 117),Z3756⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4082 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,(R Z5201 u112 112),Z1153,Z1153⟩,⟨Z2004,Z6590,Z2004,Z2004⟩,Z2946⟩,⟨⟨(R u65 Z424 65),Z4378,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5494 u91 91),Z1347,Z1347⟩,⟨(R u44 Z2243 44),Z7120,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z742,(R (R Z4787 u14 14) u78 78),Z742,Z742⟩,⟨(R u32 Z1556 32),(R Z5801 u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2601,(R Z7682 u46 46),Z2601,Z2601⟩,Z3570⟩,⟨⟨(R u4 Z973 4),(R (R Z4893 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z6262,Z1802,Z1802⟩,(R u120 (R u117 Z2783 117) 120),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25528 ok25528)
