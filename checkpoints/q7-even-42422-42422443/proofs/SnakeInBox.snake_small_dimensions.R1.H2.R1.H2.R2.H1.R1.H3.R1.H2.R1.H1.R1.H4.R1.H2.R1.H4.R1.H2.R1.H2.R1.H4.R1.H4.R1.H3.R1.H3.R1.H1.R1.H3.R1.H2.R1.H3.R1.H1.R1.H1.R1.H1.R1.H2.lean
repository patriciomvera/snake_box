import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22354 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13825064988) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 9372026971011221946454) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1153040264614051902) (lf 5704933395) (lf 5704933395)) (lf 2023639)) (node (node (lf 13624254603) (lf 139649520484396) (lf 13624254603) (lf 13624254603)) (node (lf 12819308723) (lf 1044959918052671508) (lf 12819308723) (lf 12819308723)) (lf 16913244378) (lf 3162383)) (node (node (lf 83418980840614172431630340) (lf 16107044960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 46734412161093) (lf 15235514556) (lf 46734412161093) (lf 46734412161093)) (lf 1080992019110461640) (lf 3342673)) (node (node (lf 6509797401) (lf 963882476886474828) (lf 6509797401) (lf 6509797401)) (node (lf 13893197963) (lf 990893083023835156) (lf 13893197963) (lf 13893197963)) (lf 62129454063665) (lf 3539325))) (node (node (node (lf 1597603) (lf 102261024309276) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1135039055815114848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761367) (lf 1711436586065756268)) (node (node (lf 112711552835723) (lf 12080382004) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 1022425977399590938) (lf 8120639529) (lf 8120639529)) (lf 6510338137) (lf 3244315)) (node (node (lf 1237139) (lf 139654889193596) (lf 1237139) (lf 1237139)) (node (lf 1630279) (lf 124807858077766) (lf 1630279) (lf 1630279)) (lf 614443) (lf 3391835)) (node (node (lf 55528894341157) (lf 9298122896727891165262) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 120956346155030) (lf 121509793800333) (lf 121509793800333)) (lf 958547) (lf 8053293063))) (node (node (node (lf 1368199) (lf 139646433132572) (lf 1368199) (lf 1368199)) (node (lf 3959840803) (lf 1022424876948422668) (lf 3959840803) (lf 3959840803)) (lf 1108004270018969750) (lf 69826438225983)) (node (node (lf 3288473613) (lf 13690994764) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150620029082) (lf 1022418281623388198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134705812644005) (lf 3375413)) (node (node (lf 14563877015) (lf 8855464075059188760628) (lf 14563877015) (lf 14563877015)) (node (lf 1646665) (lf 17181925596) (lf 1646665) (lf 1646665)) (lf 7584194661) (lf 3359079)) (node (node (lf 15503515811) (lf 119853210615892) (lf 15503515811) (lf 15503515811)) (node (lf 114912858300559) (lf 882808892869345328) (lf 114912858300559) (lf 114912858300559)) (lf 2056403) (lf 113258758144078))) (node (node (node (lf 1646725) (lf 8053850140) (lf 1646725) (lf 1646725)) (node (lf 103916265447589) (lf 1022435872199081998) (lf 103916265447589) (lf 103916265447589)) (lf 14564262040) (lf 3260675)) (node (node (lf 10134659219) (lf 16912449620) (lf 10134659219) (lf 10134659219)) (node (lf 17114325179) (lf 1044959919931719728) (lf 17114325179) (lf 17114325179)) (lf 131407143297191) (lf 3547567)) (node (node (lf 120409073868939) (lf 981886979791339578) (lf 120409073868939) (lf 120409073868939)) (node (lf 14564270277) (lf 1153040261258608652) (lf 14564270277) (lf 14564270277)) (lf 16980484301) (lf 3252619)) (node (node (lf 15637749927) (lf 981902374564741206) (lf 15637749927) (lf 15637749927)) (node (lf 101553901283135817486237712) (lf 120958897029176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16980549861) (lf 126450683084807)))) (node (node (node (node (lf 548875) (lf 786460) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 1144034160576036954) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430134419) (lf 140752253911108) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164280)) (node (node (lf 11476885643) (lf 918828888426643500) (lf 11476885643) (lf 11476885643)) (node (lf 12416508055) (lf 1022424877619511318) (lf 12416508055) (lf 12416508055)) (lf 53332690034775) (lf 3178773)) (node (node (lf 810731505810817156) (lf 126459138850916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926090784102505085681668) (lf 1022424880303865918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080992019110232232) (lf 3473749)) (node (node (lf 794649) (lf 8486484170782192386124) (lf 794649) (lf 794649)) (node (lf 44535388921869) (lf 140750106034196) (lf 44535388921869) (lf 44535388921869)) (lf 13577312605488242360368) (lf 3441023))) (node (node (node (lf 303109) (lf 1035940071326973980) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 1035953266674679908) (lf 1450033) (lf 1450033)) (lf 52232641372183) (lf 208915598835820)) (node (node (lf 918828891447050372) (lf 113262180548666) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622745) (lf 1044959918455324698) (lf 12416622745) (lf 12416622745)) (lf 827491) (lf 3244321)) (node (node (lf 1253401) (lf 963869282075836468) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 124808529166416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056429) (lf 3539291)) (node (node (lf 125905424130211) (lf 1035941170838765646) (lf 125905424130211) (lf 125905424130211)) (node (lf 8707854109071898132620) (lf 990888685379911706) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811059) (lf 1106004))) (node (node (node (lf 598033) (lf 1035945568885194780) (lf 598033) (lf 598033)) (node (lf 12550840499) (lf 124809334849548) (lf 12550840499) (lf 12550840499)) (lf 66526426882133) (lf 14093884496544365527102)) (node (node (lf 5436219409) (lf 117661569302606) (lf 5436219409) (lf 5436219409)) (node (lf 103916399665325) (lf 1022431475763118118) (lf 103916399665325) (lf 103916399665325)) (lf 9003074085041039229092) (lf 3522869)) (node (node (lf 972878684850667668) (lf 1080962874669400116) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7047028807) (lf 7674485122781442850828) (lf 7047028807) (lf 7047028807)) (lf 8389501029) (lf 3457387)) (node (node (lf 3288670247) (lf 8053850196) (lf 3288670247) (lf 3288670247)) (node (lf 1071971074416656582) (lf 120958896963632) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9224480056518695862450) (lf 6443139077))) (node (node (node (lf 1384601) (lf 1080989262411497500) (lf 1384601) (lf 1384601)) (node (lf 134702591025317) (lf 1022399588717477908) (lf 134702591025317) (lf 134702591025317)) (lf 12765696389844702937114) (lf 3383707)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (node (lf 516145) (lf 1022425979412856888) (lf 516145) (lf 516145)) (lf 1908841) (lf 3293509)) (node (node (lf 15944730714125) (lf 1035930175722487866) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143177) (lf 1153003977508569102) (lf 15638143177) (lf 15638143177)) (lf 7584211047) (lf 3449251)) (node (node (lf 12416589993) (lf 1035945568885276758) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595533) (lf 972881985733853246) (lf 132505178595533) (lf 132505178595533)) (lf 2023543) (lf 139647037456480)))) (node (node (node (node (lf 1204357) (lf 983068) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 9371981937213971415130) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 140752254074968) (lf 48933972369429) (lf 48933972369429)) (lf 1040507)) (node (node (lf 42333143932939) (lf 9298122878036193493036) (lf 42333143932939) (lf 42333143932939)) (node (lf 16577257623) (lf 124809334931478) (lf 16577257623) (lf 16577257623)) (lf 69825498701911) (lf 3293461)) (node (node (lf 1252013892092182534) (lf 139653278580836) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 125907571876035) (lf 1022435875822960708) (lf 125907571876035) (lf 125907571876035)) (lf 893003) (lf 3424599)) (node (node (lf 3422904355) (lf 1144026463994642508) (lf 3422904355) (lf 3422904355)) (node (lf 12249124496039062568972) (lf 891794096388620308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141303419314385) (lf 229381))) (node (node (node (lf 1351813) (lf 113256140750876) (lf 1351813) (lf 1351813)) (node (lf 132503030833321) (lf 1144052852273938552) (lf 132503030833321) (lf 132503030833321)) (lf 119311441748119) (lf 139104664527037)) (node (node (lf 13892722831) (lf 12483035194) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957909034) (lf 124807187562532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1859779) (lf 3309861)) (node (node (lf 204821) (lf 981883681256456244) (lf 204821) (lf 204821)) (node (lf 118211393151171) (lf 124809066037336) (lf 118211393151171) (lf 118211393151171)) (lf 1958091) (lf 3408225)) (node (node (lf 6641602578041397330052) (lf 9371981930616901648462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 52232238784583) (lf 1153040262198132762) (lf 52232238784583) (lf 52232238784583)) (lf 2056437) (lf 16912449543))) (node (node (node (lf 79791760605869320014184452) (lf 119853210615836) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 1022407284896333838) (lf 12550824099) (lf 12550824099)) (lf 66526426865689) (lf 1153061709118619838)) (node (node (lf 11879456909) (lf 126457662455886) (lf 11879456909) (lf 11879456909)) (node (lf 103916332548268) (lf 1022418282294476848) (lf 103916332548268) (lf 103916332548268)) (lf 57731273252903) (lf 3440955)) (node (node (lf 50031738707987) (lf 927843784262795322) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973352521) (lf 990888684440387596) (lf 5973352521) (lf 5973352521)) (lf 8389500973) (lf 3441009)) (node (node (lf 3825541157) (lf 126451891093588) (lf 3825541157) (lf 3825541157)) (node (lf 1071970524325265550) (lf 990896383437815856) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131093) (lf 1026938371845161046))) (node (node (node (lf 1138699) (lf 1144040757645852700) (lf 1138699) (lf 1138699)) (node (lf 134702859460757) (lf 1022418280415428628) (lf 134702859460757) (lf 134702859460757)) (lf 1126020867820241098) (lf 3260681)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 1044959920468590648) (lf 13356277955) (lf 13356277955)) (lf 66528037642343) (lf 3260743)) (node (node (lf 12819062935) (lf 1026922977675739194) (lf 12819062935) (lf 12819062935)) (node (lf 6107537483) (lf 1153025967741452302) (lf 6107537483) (lf 6107537483)) (lf 8523735119) (lf 3187075)) (node (node (lf 3959791659) (lf 8486529212276024311894) (lf 3959791659) (lf 3959791659)) (node (lf 941365585509941392) (lf 120959433932868) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800679) (lf 1144040757645852679)))) (node (node (node (node (lf 1335435) (lf 1026919677798285340) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 125352379449440) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623764) (lf 140753059414120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089211)) (node (node (lf 80999653353768227677749252) (lf 1080958476085887020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989973884518550) (lf 1022413882771505178) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 69825364451407) (lf 3227927)) (node (node (lf 10268893331) (lf 16107110512) (lf 10268893331) (lf 10268893331)) (node (lf 8412634141899923931268) (lf 140752723673156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909387) (lf 3227993)) (node (node (lf 1351717) (lf 963883575726997582) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 140752253517844) (lf 121510062301381) (lf 121510062301381)) (lf 9445818464107210014928) (lf 8926265372))) (node (node (node (lf 319495) (lf 117653516222492) (lf 319495) (lf 319495)) (node (lf 131953275011216) (lf 1022408384273760268) (lf 131953275011216) (lf 131953275011216)) (lf 1108004270019068102) (lf 9445872513900345131196)) (node (node (lf 1140973581) (lf 139650460008506) (lf 1140973581) (lf 1140973581)) (node (lf 105016045559963) (lf 1022435873675477028) (lf 105016045559963) (lf 105016045559963)) (lf 107598678076773038304280644) (lf 3375405)) (node (node (lf 729113) (lf 98964100350004) (lf 729113) (lf 729113)) (node (lf 7896134315035445444742) (lf 15235514462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056395) (lf 3391845)) (node (node (lf 1368103) (lf 1026938369496236116) (lf 1368103) (lf 1368103)) (node (lf 52232104501263) (lf 140752253665318) (lf 52232104501263) (lf 52232104501263)) (lf 2023651) (lf 112156629106695))) (node (node (node (lf 1646727) (lf 1144034160575987740) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 124807187382286) (lf 31339638464533) (lf 31339638464533)) (lf 14564376776) (lf 17249059068)) (node (node (lf 1543675923) (lf 786516) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 138001327194160) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 3350935)) (node (node (lf 14698111123) (lf 963872581281824826) (lf 14698111123) (lf 14698111123)) (node (lf 14027399367) (lf 120958896668684) (lf 14027399367) (lf 14027399367)) (lf 16175177901) (lf 3391859)) (node (node (lf 7046897705) (lf 139646433427540) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 120958090985520) (lf 62128917192783) (lf 62128917192783)) (lf 8389566517) (lf 1144031961552699399))) (node (node (node (lf 1812062219) (lf 113261241024556) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759956) (lf 1022431474555158548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1126020317460381850) (lf 3244301)) (node (node (lf 46731190542357) (lf 14630715482) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 124807858847814) (lf 14161633475) (lf 14161633475)) (lf 66527500738601) (lf 3457359)) (node (node (lf 12751945878) (lf 1144016568390189114) (lf 12751945878) (lf 12751945878)) (node (lf 14698520779) (lf 846766899831537684) (lf 14698520779) (lf 14698520779)) (lf 17114718439) (lf 3416479)) (node (node (lf 11611234443) (lf 8855473100950141190230) (lf 11611234443) (lf 11611234443)) (node (lf 1080978823225868432) (lf 140751985410136) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114783959) (lf 94564442800156))))) (node (node (node (node (node (lf 90119) (lf 688156) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 1144031961552978006) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 140752253861950) (lf 6107619411) (lf 6107619411)) (lf 66528440295513)) (node (node (lf 10403045515) (lf 810742497369554988) (lf 10403045515) (lf 10403045515)) (node (lf 12819308711) (lf 140752723279892) (lf 12819308711) (lf 12819308711)) (lf 138553297944780) (lf 3211535)) (node (node (lf 83418980840616371656237060) (lf 983136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 55530505183301) (lf 15235252318) (lf 55530505183301) (lf 55530505183301)) (lf 1080992019110461608) (lf 3375445)) (node (node (lf 237585) (lf 9298122895628379537484) (lf 237585) (lf 237585)) (node (lf 14698504387) (lf 855787293226024980) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 927853678659469340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1144046255204073568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232775721031) (lf 208915598884980)) (node (node (lf 774698310208405636) (lf 12080578612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8120639513) (lf 1022431474957811738) (lf 8120639513) (lf 8120639513)) (lf 6510338129) (lf 3375389)) (node (node (lf 14429642899) (lf 837768493180338228) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990211) (lf 1044959921408114758) (lf 47834057990211) (lf 47834057990211)) (lf 109412288176133264657432618) (lf 3440987)) (node (node (lf 88253503491431971867082756) (lf 9371909873022863589454) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132676) (lf 140752253534230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947) (lf 1135001673023848492))) (node (node (node (lf 1630343) (lf 981902372551442460) (lf 1630343) (lf 1630343)) (node (lf 3959840787) (lf 1022425976460066828) (lf 3959840787) (lf 3959840787)) (lf 1108003719927611542) (lf 14093884496544902529118)) (node (node (lf 5435957261) (lf 138552156323916) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150619963546) (lf 124807187578918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 128108474179749) (lf 3391797)) (node (node (lf 12416393365) (lf 1026919679140855860) (lf 12416393365) (lf 12416393365)) (node (lf 4899528773) (lf 127558583386206) (lf 4899528773) (lf 4899528773)) (lf 8389533805) (lf 3424615)) (node (node (lf 1035920284480454790) (lf 1144034160575987796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 891816092124102704) (lf 131405666967751) (lf 131405666967751)) (lf 1859795) (lf 1135020364721520718))) (node (node (node (lf 1253521) (lf 138546787385372) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 124809334865934) (lf 103916265447573) (lf 103916265447573)) (lf 1794139) (lf 3416479)) (node (node (lf 10403094675) (lf 17046683732) (lf 10403094675) (lf 10403094675)) (node (lf 2089151) (lf 140752723509296) (lf 2089151) (lf 2089151)) (lf 9076870068535266394310) (lf 3178821)) (node (node (lf 981886983751221386) (lf 8486484160886587736122) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638012101) (lf 140752253452300) (lf 15638012101) (lf 15638012101)) (lf 16980484269) (lf 3375481)) (node (node (lf 11879653541) (lf 9298140915524447191126) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298487312) (lf 140750106329144) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16980549813) (lf 126452897726560)))) (node (node (node (node (lf 286739) (lf 15301640220) (lf 286739) (lf 286739)) (node (lf 11068532859376786292748) (lf 8486529214475047567450) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569923) (lf 990910679236673616) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466033208)) (node (node (lf 13624369291) (lf 927836087681400876) (lf 13624369291) (lf 13624369291)) (node (lf 16577405095) (lf 1022425977131155478) (lf 16577405095) (lf 16577405095)) (lf 53332690034767) (lf 3195157)) (node (node (lf 98966046916740) (lf 131956697071716) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 124809335259198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992018976014504) (lf 3490133)) (node (node (lf 794641) (lf 1026932871938179148) (lf 794641) (lf 794641)) (node (lf 44535388872717) (lf 990896381558767636) (lf 44535388872717) (lf 44535388872717)) (lf 13577312604388730732592) (lf 3473791))) (node (node (node (lf 565253) (lf 1080976068271767580) (lf 565253) (lf 565253)) (node (lf 7583703085) (lf 9298240003512342544486) (lf 7583703085) (lf 7583703085)) (lf 103367511432038939215151174) (lf 141304224719069)) (node (node (lf 918828891648401540) (lf 12482936890) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716906541208) (lf 140752723329050) (lf 101716906541208) (lf 101716906541208)) (lf 843875) (lf 3277089)) (node (node (lf 1677910037) (lf 98964100251700) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821732469624815622) (lf 1044959922079203408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941707) (lf 3277151)) (node (node (lf 99517413499043) (lf 1080977167783559246) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 972880883940524058) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987) (lf 1089632))) (node (node (node (lf 335897) (lf 117655797940252) (lf 335897) (lf 335897)) (node (lf 12148170899) (lf 124803965763596) (lf 12148170899) (lf 12148170899)) (lf 66526963769431) (lf 115457101795695841518534718)) (node (node (lf 9731956877) (lf 119860592590926) (lf 9731956877) (lf 9731956877)) (node (lf 139100906021045) (lf 1022435873809694758) (lf 139100906021045) (lf 139100906021045)) (lf 9003056068993060733092) (lf 3277113)) (node (node (lf 1269787) (lf 1144013269855305780) (lf 1269787) (lf 1269787)) (node (lf 5436416069) (lf 846758103201513484) (lf 5436416069) (lf 5436416069)) (lf 7315693645) (lf 3285391)) (node (node (lf 3825541159) (lf 138546787385428) (lf 3825541159) (lf 3825541159)) (node (lf 936862535504150670) (lf 103365904941104) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157) (lf 6443139079))) (node (node (node (lf 1646745) (lf 125352379449372) (lf 1646745) (lf 1646745)) (node (lf 134702591025301) (lf 1022407285298987028) (lf 134702591025301) (lf 134702591025301)) (lf 12765696388194831515674) (lf 3178761)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (node (lf 466993) (lf 1022431476971077688) (lf 466993) (lf 466993)) (lf 62129454243941) (lf 3162439)) (node (node (lf 1946329101) (lf 1080966172667281466) (lf 1946329101) (lf 1946329101)) (node (lf 8560262142083443769540) (lf 1153012773601722382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523751535) (lf 3473785)) (node (node (lf 15637815465) (lf 1080981565830070358) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579145) (lf 120959031279678) (lf 132505178579145) (lf 132505178579145)) (lf 8523817079) (lf 1035953267681312868)))) (node (node (node (node (lf 1204359) (lf 16912449564) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 9298239996915272777818) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 140751984640088) (lf 48933972254741) (lf 48933972254741)) (lf 1007707)) (node (node (lf 24740957921293) (lf 981879283209945132) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287270054) (lf 124804636852246) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 69825498701903) (lf 3326229)) (node (node (lf 10256777027746147745798) (lf 131956831289446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 125907840311491) (lf 124809335308356) (lf 125907840311491) (lf 125907840311491)) (lf 892971) (lf 3490135)) (node (node (lf 11208532131) (lf 9298194953222417596492) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 990906277163565076) (lf 121510062301387) (lf 121510062301387)) (lf 141303419314353) (lf 1089564))) (node (node (node (lf 1613957) (lf 1026933971449659420) (lf 1613957) (lf 1613957)) (node (lf 132503030833297) (lf 1022395190134030348) (lf 132503030833297) (lf 132503030833297)) (lf 135804250415303) (lf 139104664395965)) (node (node (lf 13892706443) (lf 126456320278586) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957909018) (lf 1022424878559035428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1859747) (lf 3162407)) (node (node (lf 3825410069) (lf 1026919677798645812) (lf 3825410069) (lf 3825410069)) (node (lf 127007486173379) (lf 1044959922616074328) (lf 127007486173379) (lf 127007486173379)) (lf 1958059) (lf 3490145)) (node (node (lf 8412490009117514285188) (lf 9298239990318203011150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 846773497975144484) (lf 44535523106831) (lf 44535523106831)) (lf 2007267) (lf 17046683655))) (node (node (node (lf 1187975) (lf 1026940568519524380) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 1022408384407977998) (lf 12550824083) (lf 12550824083)) (lf 103971162662587912732344344) (lf 1148555360443678910)) (node (node (lf 14026940557) (lf 138552290541646) (lf 14026940557) (lf 14026940557)) (node (lf 138551150198964) (lf 103365904982064) (lf 138551150198964) (lf 138551150198964)) (lf 108203214782563847118798918) (lf 3473723)) (node (node (lf 50031738707979) (lf 9298086856935755857978) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047094345) (lf 990893082486964236) (lf 7047094345) (lf 7047094345)) (lf 7315497005) (lf 3457393)) (node (node (lf 7046766629) (lf 1135033558256894036) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 990906279042613296) (lf 1712209) (lf 1712209)) (lf 8121131061) (lf 1035945571099918422))) (node (node (node (lf 1006739467) (lf 131949449314332) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 124807187431444) (lf 134702322458773) (lf 134702322458773)) (lf 1126020867820241050) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 14630518874) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 140752723574840) (lf 14161584323) (lf 14161584323)) (lf 66527500754985) (lf 3342663)) (node (node (lf 12819062927) (lf 9298185936127558189114) (lf 12819062927) (lf 12819062927)) (node (lf 6107553867) (lf 990910674807488526) (lf 6107553867) (lf 6107553867)) (lf 16175194343) (lf 3219847)) (node (node (lf 3959775267) (lf 8855464093750886432854) (lf 3959775267) (lf 3959775267)) (node (lf 8855378520966094717072) (lf 140750643232836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800663) (lf 11543085084)))) (node (node (node (node (lf 1597579) (lf 1035926877187244060) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 1144039658134208608) (lf 103915460010125) (lf 103915460010125)) (lf 102762974708232082422267924) (lf 2056411)) (node (node (lf 81000833945388945089052676) (lf 1135001672419639340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515577) (lf 1022418280818081818) (lf 1515577) (lf 1515577)) (lf 69825364418639) (lf 3277079)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (node (lf 1026930679425286276) (lf 1022431477910601798) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909355) (lf 3277145)) (node (node (lf 55528894275619) (lf 113256140800078) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 846773497035620374) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014896) (lf 9060483100))) (node (node (node (lf 581639) (lf 6443139100) (lf 581639) (lf 581639)) (node (lf 131953274978448) (lf 1022413881831981068) (lf 131953274978448) (lf 131953274978448)) (lf 972895731106496662) (lf 9445872513900345000124)) (node (node (lf 139279) (lf 113263388508236) (lf 139279) (lf 139279)) (node (lf 103916399648923) (lf 124809335046180) (lf 103916399648923) (lf 103916399648923)) (lf 107598678076773038304280612) (lf 3457325)) (node (node (lf 5973155865) (lf 1135006070466150452) (lf 5973155865) (lf 5973155865)) (node (lf 8486430125394151096454) (lf 127558584336488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056363) (lf 3424613)) (node (node (lf 1324080283297005574) (lf 1035945568885194836) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100949364644900102929465414) (lf 846777896827027504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023635) (lf 1135019265209892940))) (node (node (node (lf 1187973) (lf 125351037239324) (lf 1187973) (lf 1187973)) (node (lf 11363716797751741530148) (lf 1022424877082640398) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 119311374549144) (lf 17249059056)) (node (node (lf 1812111379) (lf 15301640276) (lf 1812111379) (lf 1812111379)) (node (lf 8523341883) (lf 1022424879364341808) (lf 8523341883) (lf 8523341883)) (lf 131407277777063) (lf 3375425)) (node (node (lf 12550627467) (lf 8486466146488078221370) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 140750105968652) (lf 14564270279) (lf 14564270279)) (lf 16980484325) (lf 3424627)) (node (node (lf 11342766245) (lf 981902372954128470) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 140752253747248) (lf 62128917192781) (lf 62128917192781)) (lf 7852564565) (lf 119855693693018))) (node (node (node (lf 9597722763) (lf 119858310889516) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 1022435872601735188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139103053766861) (lf 3260685)) (node (node (lf 46732801187861) (lf 138553095848026) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 124808529936464) (lf 1613893) (lf 1613893)) (lf 132506789404901) (lf 3178833)) (node (node (lf 12751945870) (lf 927853679867445324) (lf 12751945870) (lf 12751945870)) (node (lf 13758980235) (lf 846773496901402644) (lf 13758980235) (lf 13758980235)) (lf 16040911055) (lf 3441021)) (node (node (lf 12550758563) (lf 1035945570093285462) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 17181671612) (lf 1728595) (lf 1728595)) (lf 2089207) (lf 12080021532))))) (node (node (node (node (node (lf 155655) (lf 14362001436) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 1026940568519573594) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 140750239809598) (lf 14698602707) (lf 14698602707)) (lf 66527500640313)) (node (node (lf 11476787339) (lf 837764095133827116) (lf 11476787339) (lf 11476787339)) (node (lf 12819308695) (lf 1022407285433204758) (lf 12819308695) (lf 12819308695)) (lf 138553297944780) (lf 3244303)) (node (node (lf 810731505810817156) (lf 16912449632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55531042054213) (lf 127558584074344) (lf 55531042054213) (lf 55531042054213)) (lf 8855486620552901755048) (lf 3391829)) (node (node (lf 6509797393) (lf 9371909871923351961676) (lf 6509797393) (lf 6509797393)) (node (lf 14698504331) (lf 120958896734228) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 106501) (lf 112156629106716) (lf 106501) (lf 106501)) (node (lf 8707709974640019669132) (lf 139646433427552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 52232775720983) (lf 208915598884972)) (node (node (lf 918813498284261508) (lf 139650057355316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11511308765289616048152) (lf 1022435873004388378) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510288977) (lf 3178785)) (node (node (lf 14429642899) (lf 918833286473154612) (lf 14429642899) (lf 14429642899)) (node (lf 56630687948871) (lf 1022435876628267088) (lf 56630687948871) (lf 56630687948871)) (lf 1958125) (lf 3473755)) (node (node (lf 88255274414891845003001860) (lf 981897974907617358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 140747555454998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974931) (lf 1135001673158066220))) (node (node (node (lf 204817) (lf 117654187327516) (lf 204817) (lf 204817)) (node (lf 11289668610479358230546) (lf 1022431474018287628) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1777753) (lf 14093884496544902529086)) (node (node (lf 401425) (lf 139651667968076) (lf 401425) (lf 401425)) (node (lf 9224218816401005428890) (lf 1022424878693253158) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 134705543946405) (lf 3424565)) (node (node (lf 14563877013) (lf 8855473082258443518004) (lf 14563877013) (lf 14563877013)) (node (lf 5436416071) (lf 17181728862) (lf 5436416071) (lf 5436416071)) (lf 7584194637) (lf 3457383)) (node (node (lf 1384489) (lf 125351037239380) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 936852088397889584) (lf 114912858267791) (lf 114912858267791)) (lf 1859763) (lf 1135020364117164039))) (node (node (node (lf 1384593) (lf 139646433230876) (lf 1384593) (lf 1384593)) (node (lf 134702859493557) (lf 1044959917650018318) (lf 134702859493557) (lf 134702859493557)) (lf 12765696389844703002698) (lf 3514795)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (node (lf 4228325425) (lf 124807187726392) (lf 4228325425) (lf 4228325425)) (lf 9076870068535266394278) (lf 3195205)) (node (node (lf 1946378261) (lf 9298140900131284402234) (lf 1946378261) (lf 1946378261)) (node (lf 14564335817) (lf 1153049057351761932) (lf 14564335817) (lf 14564335817)) (lf 15906480301) (lf 3408249)) (node (node (lf 12416524453) (lf 9371927891819419615318) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 990906279579484216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16443547829) (lf 138547391594592)))) (node (node (node (node (lf 548899) (lf 15435874332) (lf 548899) (lf 548899)) (node (lf 11068532857727317475340) (lf 1026940569861783642) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 140752254009424) (lf 14698569875) (lf 14698569875)) (lf 13872496542763149099064)) (node (node (lf 7453250302387237781643) (lf 1035922479140995116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577405079) (lf 1022431474689376278) (lf 16577405079) (lf 16577405079)) (lf 69825498701915) (lf 3227925)) (node (node (lf 98966248267908) (lf 15301804132) (lf 98966248267908) (lf 98966248267908)) (node (lf 97926681115941660810297348) (lf 1022425980218163268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 909421) (lf 3539285)) (node (node (lf 1297089471120080912) (lf 1080976068271931468) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 12249124497688531386436) (lf 1153025968144105492) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507192074417) (lf 3506559))) (node (node (node (lf 1155205) (lf 112158239719452) (lf 1155205) (lf 1155205)) (node (lf 7583703057) (lf 9372026979807314968678) (lf 7583703057) (lf 7583703057)) (lf 103367511432038939215151126) (lf 141304224719037)) (node (node (lf 1215980696489771014) (lf 117660227125306) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1531963) (lf 1022408385884373028) (lf 1531963) (lf 1531963)) (lf 1876195) (lf 3195173)) (node (node (lf 204823) (lf 1144013269855010868) (lf 204823) (lf 204823)) (node (lf 98531217821735768226848774) (lf 140752723771472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941675) (lf 3318163)) (node (node (lf 125906229436579) (lf 1144027563506270286) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898083468) (lf 990899680496353306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 111830139851395718072385586) (lf 1106016))) (node (node (node (lf 598041) (lf 1135024762163740700) (lf 598041) (lf 598041)) (node (lf 1532083) (lf 1044959917515800588) (lf 1532083) (lf 1532083)) (lf 66526963769429) (lf 1153061709118619886)) (node (node (lf 11879456911) (lf 13825212494) (lf 11879456911) (lf 11879456911)) (node (lf 139100906021037) (lf 124809335062566) (lf 139100906021037) (lf 139100906021037)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 32437539397643) (lf 918836585008037946) (lf 32437539397643) (lf 32437539397643)) (node (lf 5973286981) (lf 990873291277369356) (lf 5973286981) (lf 5973286981)) (lf 7315693613) (lf 3375473)) (node (node (lf 7046766631) (lf 139646433230932) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416656526) (lf 1044938479454978096) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389599349) (lf 117654187327493))) (node (node (node (lf 1646761) (lf 1080990361923141660) (lf 1646761) (lf 1646761)) (node (lf 103915996881045) (lf 1022408384810631188) (lf 103915996881045) (lf 103915996881045)) (lf 104576584825607806998102042) (lf 3211529)) (node (node (lf 14161207443) (lf 14362280022) (lf 14161207443) (lf 14161207443)) (node (lf 175926021652528) (lf 1022435875017654328) (lf 175926021652528) (lf 175926021652528)) (lf 66527500755045) (lf 3211591)) (node (node (lf 1279038238836817932) (lf 1135009369001033786) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 846773496498749454) (lf 1663051) (lf 1663051)) (lf 7584211023) (lf 3506553)) (node (node (lf 15637881001) (lf 117655798022230) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579089) (lf 140750240579646) (lf 132505178579089) (lf 132505178579089)) (lf 8121147495) (lf 125352379449351)))) (node (node (node (node (lf 1335431) (lf 17046683676) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 1035953265466703968) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327403610133) (lf 1153049062452035672) (lf 64327403610133) (lf 64327403610133)) (lf 1007675)) (node (node (lf 42333143965709) (lf 1026915279752134700) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287270038) (lf 1044959918186889238) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 52232909938767) (lf 3162391)) (node (node (lf 1252047977019793414) (lf 15436021862) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 125907840344261) (lf 124807723860036) (lf 125907840344261) (lf 125907840344261)) (lf 909411) (lf 3178841)) (node (node (lf 11476967587) (lf 9371981929517390020684) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 936830092662407188) (lf 114912724082829) (lf 114912724082829)) (lf 132506789224625) (lf 229383))) (node (node (node (lf 122887) (lf 1080977167783411740) (lf 122887) (lf 122887)) (node (lf 97318323159184) (lf 1022398488668962828) (lf 97318323159184) (lf 97318323159184)) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 927820697673220230) (lf 12483231802) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11585104751532957843482) (lf 1022425978070679588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1876069) (lf 3211559)) (node (node (lf 5972893717) (lf 1035926877187604532) (lf 5972893717) (lf 5972893717)) (node (lf 127008023044291) (lf 140751984681048) (lf 127008023044291) (lf 127008023044291)) (lf 1859787) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 9372026966613175435342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61029271347279) (lf 140752253648932) (lf 61029271347279) (lf 61029271347279)) (lf 2007251) (lf 112156629106693))) (node (node (node (lf 1253511) (lf 1035947767908483100) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 1022413881966198798) (lf 1482805) (lf 1482805)) (lf 103972048106303450790821912) (lf 141304359002353)) (node (node (lf 14027202705) (lf 14362001492) (lf 14027202705) (lf 14027202705)) (node (lf 138551150198956) (lf 124807187660848) (lf 138551150198956) (lf 138551150198956)) (lf 108203214782563847118798886) (lf 3506491)) (node (node (lf 10404368996933625331722) (lf 1035930175722389562) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7047159881) (lf 855787292689154060) (lf 7047159881) (lf 7047159881)) (lf 16980517101) (lf 3482023)) (node (node (lf 3825606697) (lf 1144040757645852756) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412365) (lf 990910677089189936) (lf 53331750412365) (lf 53331750412365)) (lf 8389566565) (lf 117656804851798))) (node (node (node (lf 1812045835) (lf 1144046255204073500) (lf 1812045835) (lf 1812045835)) (node (lf 6936804533563976614036) (lf 1022424877485293588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1126020867820175514) (lf 3326217)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 124807321976894) (lf 13624729795) (lf 13624729795)) (lf 66528037642341) (lf 3375437)) (node (node (lf 12819030159) (lf 9298194943326812946490) (lf 12819030159) (lf 12819030159)) (node (lf 6107521091) (lf 140752253468686) (lf 6107521091) (lf 6107521091)) (lf 17114734831) (lf 3375485)) (node (node (lf 11611234467) (lf 1026938370838528086) (lf 11611234467) (lf 11611234467)) (node (lf 1080978823360118928) (lf 972891881338503248) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986798679) (lf 927836086473162780)))) (node (node (node (node (lf 1335443) (lf 98964099989532) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 1080990361923141728) (lf 130303739076749) (lf 130303739076749)) (lf 12544308434414017740820) (lf 2056379)) (node (node (lf 81000834017446539126980612) (lf 1144008871808598060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639541) (lf 124807187480602) (lf 8120639541) (lf 8120639541)) (lf 12913153249393756520526) (lf 3293463)) (node (node (lf 1253527) (lf 139654083887216) (lf 1253527) (lf 1253527)) (node (lf 1026932878448541828) (lf 1022435875957178438) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811051) (lf 3342681)) (node (node (lf 55528357437477) (lf 8043744299713359953998) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301325) (lf 103364160110614) (lf 121510062301325) (lf 121510062301325)) (lf 8892402629997261095088) (lf 125351036682247))) (node (node (node (lf 1171591) (lf 125351037141020) (lf 1171591) (lf 1171591)) (node (lf 1080961228892078224) (lf 1022418279878557708) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1108004270019068054) (lf 9335178535360133824700)) (node (node (lf 5435957263) (lf 117661435084876) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 1044959919126413348) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076771388835266596) (lf 3309873)) (node (node (lf 10268893333) (lf 1144013269855109172) (lf 10268893333) (lf 10268893333)) (node (lf 8486466154191170060422) (lf 17181671523) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1663147) (lf 3457381)) (node (node (lf 10847144904496058220550) (lf 117655797940308) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644899552838074382) (lf 990893084902883376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023603) (lf 1135019265344110668))) (node (node (node (lf 1253509) (lf 126450683084828) (lf 1253509) (lf 1253509)) (node (lf 11363716797751741530132) (lf 1022425976594284558) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 14564376728) (lf 17249042672)) (node (node (lf 1812127763) (lf 15435874388) (lf 1812127763) (lf 1812127763)) (node (lf 1564859) (lf 1022431476434206768) (lf 1564859) (lf 1564859)) (lf 135805324288199) (lf 3408193)) (node (node (lf 14698111115) (lf 9298122885732774887482) (lf 14698111115) (lf 14698111115)) (node (lf 15638012103) (lf 990899679556829196) (lf 15638012103) (lf 15638012103)) (lf 15906676941) (lf 3473779)) (node (node (lf 11879653543) (lf 8412697199984778100822) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461298487368) (lf 1153049059767681072) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 7852564533) (lf 125353251864672))) (node (node (node (lf 10403029131) (lf 11543511084) (lf 10403029131) (lf 10403029131)) (node (lf 9002857884217955877012) (lf 124809334915092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 138553297944780) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 15301640288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505150531) (lf 118759873077336) (lf 55530505150531) (lf 55530505150531)) (lf 132506789404873) (lf 3244369)) (node (node (lf 12751913102) (lf 9298086866831360507980) (lf 12751913102) (lf 12751913102)) (node (lf 13893198019) (lf 990888684977258516) (lf 13893198019) (lf 13893198019)) (lf 17114718415) (lf 3473789)) (node (node (lf 12550758539) (lf 9371981935014948159574) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 140753059151976) (lf 5839167571) (lf 5839167571)) (lf 16577781975) (lf 12482723868))))) (node (node (node (node (node (lf 155659) (lf 14630469660) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 1080983764853325914) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134467) (lf 120959433162820) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164312)) (node (node (lf 13624270987) (lf 8043699245025388494892) (lf 13624270987) (lf 13624270987)) (node (lf 16577454265) (lf 124807187447830) (lf 16577454265) (lf 16577454265)) (lf 16913244364) (lf 3260687)) (node (node (lf 83572884127876) (lf 17046683744) (lf 83572884127876) (lf 83572884127876)) (node (lf 55531042086981) (lf 17181728956) (lf 55531042086981) (lf 55531042086981)) (lf 1049465172316979368) (lf 3424597)) (node (node (lf 794653) (lf 981896875395989580) (lf 794653) (lf 794653)) (node (lf 1679437) (lf 103364025892884) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 3408255))) (node (node (node (lf 172037) (lf 1026932871938015260) (lf 172037) (lf 172037)) (node (lf 8707709976289488437388) (lf 1144052852273938528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106488855) (lf 1711436586065756268)) (node (node (lf 7527046280383705464964) (lf 112162668904506) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416622761) (lf 124809334964250) (lf 12416622761) (lf 12416622761)) (lf 1585320401457315920) (lf 3211553)) (node (node (lf 1761431) (lf 927840485727911988) (lf 1761431) (lf 1761431)) (node (lf 98530627489893313900199942) (lf 124809335406672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941731) (lf 3490139)) (node (node (lf 88255274414894044227608580) (lf 9371927887421373104206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8707800064226900869260) (lf 846773497304055834) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899) (lf 1089620))) (node (node (node (lf 335889) (lf 1026938369496236060) (lf 335889) (lf 335889)) (node (lf 1482931) (lf 1022435872064864268) (lf 1482931) (lf 1482931)) (lf 53332287348821) (lf 14093884496544902398014)) (node (node (lf 663569) (lf 13825114190) (lf 663569) (lf 663569)) (node (lf 9224227823600260169882) (lf 1022425978204897318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9003074085041039229124) (lf 3473717)) (node (node (lf 14564139161) (lf 1035926878395613236) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 140753059471464) (lf 5973286983) (lf 5973286983)) (lf 7584194605) (lf 3359083)) (node (node (lf 2751782949) (lf 126450683084884) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 972880885416919088) (lf 131405666967695) (lf 131405666967695)) (lf 1728691) (lf 1144027563506122759))) (node (node (node (lf 1646737) (lf 1035953265466703900) (lf 1646737) (lf 1646737)) (node (lf 101716973625493) (lf 140752723230734) (lf 101716973625493) (lf 101716973625493)) (lf 12765696389844703002650) (lf 3547567)) (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (node (lf 516153) (lf 1022424879901212728) (lf 516153) (lf 516153)) (lf 9076870067985174806694) (lf 3260741)) (node (node (lf 1946378253) (lf 1026922976333529146) (lf 1946378253) (lf 1946378253)) (node (lf 15638077641) (lf 666610816484802574) (lf 15638077641) (lf 15638077641)) (lf 1957999) (lf 3424633)) (node (node (lf 15637749925) (lf 1026938369496318038) (lf 15637749925) (lf 15637749925)) (node (lf 101553901350691461164236816) (lf 140752253812792) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 138554908639412) (lf 139646903238752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 9298194960918998990938) (lf 103915728511147) (lf 103915728511147)) (node (lf 981902380672499858) (lf 120960775340120) (lf 981902380672499858) (lf 981902380672499858)) (lf 1024123)) (node (node (lf 1155085) (lf 963864884700430380) (lf 1155085) (lf 1155085)) (node (lf 12819161239) (lf 1022435872735952918) (lf 12819161239) (lf 12819161239)) (lf 53332690001999) (lf 3277077)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (node (lf 97926681115943860034904068) (lf 1022431477776384068) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 893027) (lf 3359063)) (node (node (lf 2617548835) (lf 1135019264605683788) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 990899680093700116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507191877809) (lf 3539327))) (node (node (node (lf 1220741) (lf 981897974504865820) (lf 1220741) (lf 1220741)) (node (lf 11216124826914660876304) (lf 1135033558257041510) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 103367511405016791359471638) (lf 141304224522429)) (node (node (lf 9961593089371192508422) (lf 119859250413626) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 32439015923739) (lf 1022418281489170468) (lf 32439015923739) (lf 32439015923739)) (lf 1892579) (lf 3260709)) (node (node (lf 5972893719) (lf 963869284357554228) (lf 5972893719) (lf 5972893719)) (node (lf 118211393167559) (lf 124809335472216) (lf 118211393167559) (lf 118211393167559)) (lf 1958115) (lf 3375457)) (node (node (lf 125906229502117) (lf 9298194954321929224270) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 990910675612794906) (lf 1695823) (lf 1695823)) (lf 2023669) (lf 16912523388))) (node (node (node (lf 598057) (lf 1144031961552699420) (lf 598057) (lf 598057)) (node (lf 1466515) (lf 140752723214348) (lf 1466515) (lf 1466515)) (lf 66526426865737) (lf 9445881521099734106302)) (node (node (lf 14026940559) (lf 125358150811726) (lf 14026940559) (lf 14026940559)) (node (lf 139100905971885) (lf 1044959919260631078) (lf 139100905971885) (lf 139100905971885)) (lf 1892455) (lf 3391803)) (node (node (lf 50031738724379) (lf 9298077849736501100602) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028805) (lf 846773496364531724) (lf 7047028805) (lf 7047028805)) (lf 8389501005) (lf 3408241)) (node (node (lf 3288670245) (lf 125352379449428) (lf 3288670245) (lf 3288670245)) (node (lf 1071971074416623758) (lf 140750106263600) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121131109) (lf 117656804655190))) (node (node (node (lf 7379454317793767374980) (lf 126451891093532) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702859460773) (lf 1022413882368851988) (lf 134702859460773) (lf 134702859460773)) (lf 121510733439131) (lf 3227913)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 124809335210040) (lf 4765294659) (lf 4765294659)) (lf 57731273498665) (lf 3227975)) (node (node (lf 10403111055) (lf 1144016568389992506) (lf 10403111055) (lf 10403111055)) (node (lf 5302231115) (lf 1153022669206519822) (lf 5302231115) (lf 5302231115)) (lf 8523735143) (lf 3539321)) (node (node (lf 1400875) (lf 1144031961552781398) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118984) (lf 972885284268736580) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8121147479) (lf 1144040757645852677)))) (node (node (node (node (lf 1204363) (lf 98962489376796) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1080989262411497568) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623812) (lf 17181671518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072827)) (node (node (lf 42334217805837) (lf 1035922479141093420) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986675349635222) (lf 1022407285701640218) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 69825364451415) (lf 3211543)) (node (node (lf 1252047976952643590) (lf 138553901154406) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 918844288368394372) (lf 1044959921273897028) (lf 918844288368394372) (lf 918844288368394372)) (lf 1007727) (lf 3211609)) (node (node (lf 11476983971) (lf 9372026965513663807564) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 1153040261795479572) (lf 121509793849541) (lf 121509793849541)) (lf 141303419117745) (lf 1105948))) (node (node (node (lf 188423) (lf 1144027563506122780) (lf 188423) (lf 188423)) (node (lf 131953275011240) (lf 1022407284762116108) (lf 131953275011240) (lf 131953275011240)) (lf 135804250415255) (lf 9445872513900345131228)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (node (lf 11585104749883086422042) (lf 1022431475628900388) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 57731139018789) (lf 3309863)) (node (node (lf 466969) (lf 1080962874132398132) (lf 466969) (lf 466969)) (node (lf 127008023109831) (lf 140752723837016) (lf 127008023109831) (lf 127008023109831)) (lf 1859755) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 117654187327572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232238784527) (lf 846773498109362214) (lf 52232238784527) (lf 52232238784527)) (lf 2007219) (lf 112159112298572))) (node (node (node (lf 1384583) (lf 1080983764853276700) (lf 1384583) (lf 1384583)) (node (lf 29140480991253) (lf 1022418280012775438) (lf 29140480991253) (lf 29140480991253)) (lf 103972048137830297584074776) (lf 141304291885296)) (node (node (lf 1204243) (lf 14630469716) (lf 1204243) (lf 1204243)) (node (lf 138551150149804) (lf 103365905178672) (lf 138551150149804) (lf 138551150149804)) (lf 108203214782563297027211302) (lf 3522875)) (node (node (lf 12550627475) (lf 1135009369000935482) (lf 12550627475) (lf 12550627475)) (node (lf 13490512069) (lf 972880883000999948) (lf 13490512069) (lf 13490512069)) (lf 16175177933) (lf 3359091)) (node (node (lf 7046832169) (lf 1144046255204073556) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434573) (lf 1153040263674527792) (lf 62127843434573) (lf 62127843434573)) (lf 8389566549) (lf 1135024762163740679))) (node (node (node (lf 5033271307) (lf 1144052852273938460) (lf 5033271307) (lf 5033271307)) (node (lf 9002857885867424759972) (lf 1022425976996937748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224362949183415074970) (lf 3195149)) (node (node (lf 46731190509587) (lf 131956025983066) (lf 46731190509587) (lf 46731190509587)) (node (lf 14161600707) (lf 124807724630084) (lf 14161600707) (lf 14161600707)) (lf 66527500738633) (lf 3457357)) (node (node (lf 10335993998) (lf 9371981919621785370682) (lf 10335993998) (lf 10335993998)) (node (lf 13893214411) (lf 1153049057485979662) (lf 13893214411) (lf 13893214411)) (lf 16175194319) (lf 3391869)) (node (node (lf 12550774955) (lf 9371972927815693402198) (lf 12550774955) (lf 12550774955)) (node (lf 1080978823360086160) (lf 118759873036376) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17114783975) (lf 981879282806915100)))) (node (node (node (node (lf 1597587) (lf 927843783054671900) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1144040757645852768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544308436063486509076) (lf 1711436586065756268)) (node (node (lf 81000834017453136398098436) (lf 1035922480349102124) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524279119913) (lf 1022424877887946778) (lf 66524279119913) (lf 66524279119913)) (lf 53332690018385) (lf 3326231)) (node (node (lf 14429659287) (lf 17046683768) (lf 14429659287) (lf 14429659287)) (node (lf 1026932878649892996) (lf 124809335324742) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1007659) (lf 3359067)) (node (node (lf 55528894308389) (lf 963883576398102606) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 990910675344359446) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107209818288) (lf 126450682527751))) (node (node (node (lf 1237127) (lf 8053751836) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 124807187365900) (lf 3959857203) (lf 3959857203)) (lf 9076770979996205891734) (lf 2089087)) (node (node (lf 139277) (lf 119860458373196) (lf 139277) (lf 139277)) (node (lf 9224227824150620029098) (lf 140752723410980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 134705812644037) (lf 3195187)) (node (node (lf 12416393367) (lf 8486529193584326639668) (lf 12416393367) (lf 12416393367)) (node (lf 8486466157489704943750) (lf 17181728988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9224444023323630321834) (lf 3506533)) (node (node (lf 15503532199) (lf 1144031961552699476) (lf 15503532199) (lf 15503532199)) (node (lf 114912858300615) (lf 855787295105073200) (lf 114912858300615) (lf 114912858300615)) (lf 2056419) (lf 113258623926350))) (node (node (node (lf 1384581) (lf 131948912312348) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 1022431474152505358) (lf 101716973740197) (lf 101716973740197)) (lf 119311374549144) (lf 3195139)) (node (node (lf 3422773267) (lf 16107044948) (lf 3422773267) (lf 3422773267)) (node (lf 17114325179) (lf 124809335144496) (lf 17114325179) (lf 17114325179)) (lf 128108608413863) (lf 3522881)) (node (node (lf 14698373275) (lf 9371909862027747311674) (lf 14698373275) (lf 14698373275)) (node (lf 14027399365) (lf 990910674673270796) (lf 14027399365) (lf 14027399365)) (lf 15906676909) (lf 3539315)) (node (node (lf 12416524455) (lf 8486484176279750525014) (lf 12416524455) (lf 12416524455)) (node (lf 101553310987325458780586000) (lf 936852088934760504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7852433461) (lf 126450683084805))) (node (node (node (lf 11476770955) (lf 125355869110316) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 124804502634516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832845004) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 15435874400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042021443) (lf 124809066807384) (lf 55531042021443) (lf 55531042021443)) (lf 132506789404841) (lf 3260753)) (node (node (lf 237593) (lf 112156629172300) (lf 237593) (lf 237593)) (node (lf 14698537163) (lf 1153018271562596372) (lf 14698537163) (lf 14698537163)) (lf 1974385) (lf 3506557)) (node (node (lf 837764100167843978) (lf 9298239994716249522262) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 990910678028714046) (lf 6107603027) (lf 6107603027)) (lf 2023655) (lf 13690830876))))))
set_option maxRecDepth 524288 in
private def p22354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186c23a44738c3611ca163c61d058d11e630d847888e3186c23844778c3611da31dc6170c7502a601680a8814b00b40524107805e041a05ac03d0169139e25784e6821700bc08540a7805a029a055c02d01550436017810c899312b426444cb895a132a272c4af09c9138e25784e2836300c40d841b5806206d20dbc031036d0c660198318862f00cc18b431d80660c7218dc03306350c7e019831e857f187415f42c18c3a0b02161c61d05850b1630e82c4899b12b4266463d8c2e18f231cc6170c7118de30b8636802b00c400a4cb98c3632e264cc0411931021e043853e99f3014407e868b0cd933de19e84b105ee172267ac5c901e60232679c53703fa07ec2e48cf1880e1024011408d8a6e14d40468c8899df2f8c1758bce99db15bc26a42f585ea0cea675c24d05ba1102674c04308752eb62598537036a08825cac56f122d2e461c080b301192e3e2bb83770799005602b801503692d9e5ca8b6707662e425aec307171e2eb40b48b5c99cf15dc1f4859e8c4f183c313477798421cda398c7310eed33962ea85490c43183c31046bb8eaa1aea671c373184933861928b208c47183c311473d8806125c23346f98eaa1be2366c4970c85189e31386cc84b708fc12d46c784b61cf43aa86c699bf071c5674c6998d2014266ec05118d2027a66dc05b00be08d2397c57309c91c7e38f87850e5e129a66cc7550e79335e2b784d28cdf1d8433780509997332c0284ccd80a233340d1473b8e761da43bd46958ee21a523acc7790eb216b2669c18d19a61a6238bc7170d171dcc3454c6999a219b24d6c0d90225268e4d68489091612344d149ad98d226b424a89ee98d3125c24c899e934b269424d89da934f279424789a6933b1244249899c8cef31a433b4cd5807e010414c475b8ed21d6c2d646c38ef21b0a340c7710d011c660c6871919a71d843544cd18ee619da4eec48d13b9333e17d8416999b1ab4336467180a219c438d4ccb8cde1d8437e4c2398460bb2393c14700dd192e2f984970806119c39387350daa1e3415a851b0c9533260f882b4989330942eb8c48998f073c0d14cc58c3615f41bf86530b7611c265ec61b08ea11cc2988cbc998707d401146d78dae1b8439443f587ea1c7a0f9c1f103e6068a2dec5bd0c9d1c463b4871099831b8436b47458eaa1d12322c6110c8a169c1584cbf98821dd265ec5bb0ca514a6294852505c6306a398c7790e6132ee2f8856f0c8532e629a85c308ed19a619284d288d319a42344cb78a0632d60f482aa9967025c183839099630ddc1d14caf8aaa196a656c67100a1307e30e853d03f607f460f4c8b89be141a63dc5570b3116f62de82be8e9315ac32145238e92148a625c5750c991e0e2fc864c8e6718742e3825104a631ec23c46638cc61dda390c7850e3d11a6309846908ce146464546498c2219220b0c61d03fa058416246698c1e1e0c3c386690cc61dd43908c4a8ccb19943994c8785ba321a655c447085932a630e824d05ba0b0222ec533194d116622c806b08b908e60938178846f08e40328236994f187416f8c1a994b187416f8652994718740af8c26888318040938298887711042dd843a86fb0e041be80228c3f184430f8c6f194318442f8856f0c89135e25584d6993f12bc2bd83370bfa139a64ec54f0c53175c3144c9b8caa193a64cc4af0966070a3a3c6690e8e148a64bc559057a070a64ac6650e4d324e3bc872098f70e0c01142f98c3a093463d408b81160be4078802299230b342b1821e991f08ac2c24c8d8e861e22645c5a50c85322625884b30045321e30e824d058d31662f9849b0c851bde3aa86f68acb159462c4c858c221912641c4ad0abe3162640c601024e0a52637cc6f0f0531fe2e384428e871da43a14c7d81a208ea63dc2dd057d31de297852518ed31e62028601024e110a321c6110c8531de2f084c898eb1c7c3c286f498e7051c1554c718e3e31be3c287748213038408446718e9619c2636c2f10675136e02084db038509fe01881db032606d213ac2750b6e09fa051c02d0432028a635c68b18d31dcc3534c67880a11ca632c0e701ca1722631c249057d3186123829498bf00bc0a1806e89c312bc270853e98bb064c0d94c5b84f209d42f281e70a0d0af60ee81db043d07fe15e819703fd316630e81f70a7d0876016821d073e029a082c0e30209315e1bc853e98ab010c1ae806e98a7086c6264c51989a02942b2821e989f0d9c2c88508989b00b405146ad8ee61ab2000c0090006000402883270cd61bae3b886ea8c4f19a43ba86269897119c23485a1189314443134c478c2e156c2f086388a1f143c31387750cd21b343ab82b10a3a16b2287c50f0a2616b4158875b0ed21b42085c0e1021530ce30d8c32988b0ff4223842a988705640ae802298831e1436643f58f0a1cba1f7c3ef00ce0fd260ecc1d08f130b62a98c2c987f049c21e4c3d849209f261dc447094d131e25684c68dbf18042e446678cce1b7a61cc24d0b9130de1898022986b186c2028c3386fe11c2618c61d049a0afa617c7870d9f1de43674c2d812e0832615c3630a1130a6308871f0e4219a433187750f0e187c28686428df71a043b886fa984f101423c4c258c260ffc2324c238db630863c28782983f11dc60ec40b081a008a60dc5fb0ca5140e031806904791406280806d0a05) (ReplayFast.packedGroup 6 0x10c6b9829b050e0a042e086170bc235dc29f85c919e60fec0588c550552177c48f8517895617b4304876b0eca1d1426985170eb222e411f88a48bbf22044a585df13b122062e885d31259170626781ed06ba141c142828705b20c842748c8d06ee0f3425680431ae60a6c6be85c10a7e0214478891f1a3617342f681f50c12238c44087650cc635922e0c5c1087a280c2e685ed0c1234443114d1b99e210f22ecc5d91a3535f616c8321124232362f88ca1191a1d2a611c3e906ee15dc61180cd0799308e2c9855707d215dc1718c23050e1d542e08d78984708a416c829b11e2308c650478586ae1e126bcc1e900860ddc6b98331065e01bc09f843d0b6a171c2e18d791afa277618d83a687c31c1c3c443158aae0fa41bb8d73008601bc1ab83a7065e0c541a083870afe12cc6c0827d020e035c57d83af1b062774089869b0de2031c1f04d85831e068a4eeca8515122a5454984b713b9360e02283e10dfa1a6408b8139151d360610b81b29aff00ac6654d7d8a7e0f346bdc2111ae935e602184ad099214fc2e48195079a02146784d778c2e010c67b87850c560e8a4eec9f713ba279a6bac0cd046935ce019802d074d35c625885c3067a0f340ba843c8dbf187412686de9adf05140864d6d87fa10626b5c68b0d2d35a62bd853e985b06646164d6781f609726b2c5d719fd358e12682df058112f62a584bc856708fc1594d6180c608ea6afc37107211a8e39086a29abb17ac3234d5b99e60afa6acc5a50a321192327c5fb05be193a6abc57b1aab17f419b84e29aa70ffc2f587089a77175c31145259a76149431c4d5185360a526a7c5e50b91119e1ff8466897b0c1c25e4d4d835e09f26a5c24919e631726a4c4b50615340e2f28d029a8f188463786469a5315ec6944d458bca131a325c14f0c95350e0d784c89a8306bc2664d3f8cde1a1269ec06d195701a423045bd87fa32aa292c5250a5a16f269dc5af0b6e193c29982be9a7306bc2af84cc9a6f018c2304d35888a0a6c3054d3387fa105a698c1f7057d332e66583e09a5f17ac2e68d269a5b07dc62e4d2b87fe1c22694c3370791349e61484650a2214643b3c62118de190a384c5d70ece30a423287870e111b8637086fc8e13146432147038bb60ff420b87090e06336437f84b908563496274832109c5348e64a84669a4313a468fc4450c0d347663786209a3703ec20e86211a331c2c3bf4cbf8c4232fc1594d178b9e100c2248c48970f03ec5c346698cd23456303870f8e1e1d8a18ac55d062a131a689c7590f0d31261838c489a23198c3b24d0f828e1182686c1ed0a09342e2e784ed0c1134260f685088a1f08fc2874d078e0e1c8a612c4030892309421587110e4534162768bad8a962eb2624cc490ee5340e0d782769a031e1c649877299ff154431047679926198c3b34cfd860e111c1fe85db082d33ee08986950cc133b625c8ce7882e1cfe385873e99bb153c3104cd78ac211ec31b4cc78a9e331c6388620999311342534cc78806326e1b88464992f07ac2824c5186e61192624c4170e021c8a61fc5d1089a181a60ec40508e12eb618384b8935b07ac28443cb8a620f2a3c2c2f106791de622486068ee70dc46124771804a3372287c60f0a1d1da62568bac8c97185432547678c1e31223b0c041192d1d7e30d8c1c8ebb00b462846698bea19a22dec6190b791d5e2558cec8eab180461f4753806e26b23a5c4ab19ad1cf6308873c83e700a40f947418c2a332239cc029198d1cd630c8c9a856b185415a44b9895212e207ec02701f9134e25584d2834b00a40d241a38052068a185c02b06150c260158308861b00ac186409d804a027204cc0250131026e012809a813f009404f4113806e044a08bc037022d045601b8114822300dc0884101804e0402056c035015902be01a80ae837b00e40de41bb807206ea081c02702050c3e015830e834f00a40d340ff804e03fa194c03b06510cae01d832a864f00ec193432d80760cb2323c6110c8d135625584d48e0b1de4382472d8ef21ce2339c7850ce51c3e3c287408dff1e14387400f8e96003a373c74b0dcd1abe3a586ae8cf71d2c33d46878e961a1a378c74b0dfd1bbe3a586f08d331d8434c468d8ec21a32370c7610ddd1b2637086c88e271cd4389470b8e6a1c2a291c7550a451c763aa87528e0f1da43b346c58ed21b12380c7690e0d1b6636c871c8de71b6438046e58db21bca35ec72d0d791ade39686b68d631cb435842458ee6091232fc7730cbd1afe3b986e48d671dc435945ad8ebe16b233ac75d0b5919ce3ab85ac848b1afc12240518cea0142336c67300a119ae33680508cc319ac028400f8cc2003a32fc65f001d0ac630a82b08567185415942b78c2a0ada312c60f0c4911b6309846c88cb184c23244678c26119a235c61308d512ee25484ba897b12a425e42f580860bd2397c4af0e5d2e3e1f48b8e9923155c6734c4b8c32312a3c1c6190f05028e06880a2821300bc0844c6d808631b2633c1f7192131662b88c58984f186c6134c638c36319a62ec61d18c507fe0ed8c5c811302240ff4105805e041210ec0d30439313e0f68c4e98a701f462941c38082070a19ec04306790cfe021833e8677010c19d433980860ce2328c6190ca1193e30c864e8c9b186432646538c32194a60dc619183506ce01881b288eb)) (q (ReplayFast.packedGroup 6 0x363666c87249b170d8c18f4d898ad60b6c41f4d878c3217ec3484d8385c6194a6becd7d102135fe0f887f29afb17444014d798bfe17225a5c76b169620142f7844b0c0e13c44068d778af235861718c1a969717e45a58d6b0c1213c46b04d6b8bf217b46b0c80d1a970b8c35e4b4b85360a743fd82e31695346e226880297572eac3c5474f849230f413b8143020d1cb6396874e98ab13d45fbc4bb17ee1822617c4f509712fde396876497eb08a411341ab844e088c0d581f900452eae38e8584970f150c3124b798abe350a5a5c247190128be30e8d4a944b03b407585c88a57280c33043ad8826036408043a5875a14ac1d24a19818e1aa40c64a038d2a04424fbc025018619824f6c4dd08660cf24f0c16b01fd067e0cf830c93bf179426643cf88260bbc18443cb87960f3a35ec5790ca508be33686bd045d27761ce83f893b301a46b049bf8bf626fa4e9c1cd0ee12746036806507ed273e11d81e3044927260708106937f0b8c3284979869219ba4bbc52b0a7a087a4bac5630bc618f21cfc395073e14fa4b1c4270225257e1e280b492b703bc2e44691848e1722139c1e7003a3194139867d898206d2026c04d0092013c0d186b10d2219f44aac0fd000e02624a5c42108b524ae07181069253130c18d491f8c0210f248ac399062d1cae343872a91f30cec27d83f691db01f405248a581fe1a24451c6950ea5227e34486b30379225e34a81128d4303f46b581128d3302bc1f1c3e30d09055606e815502261a64350488d897e0c6a322cc2118821912440c5c50b720a5a41fc6150b46148c369878b0c89168e2d185a90f0b321461782b08bbf01fc2eec0d3014917661bf84788a1f078c0da437d86fa35a218ac1e503650bde0968d6501ba1a1434c8112832b065430b894a832b0fa42bb8557050a0ddc1e48043079a0c546b9853f010a143c143819507520e8c06587850bba346a0cac19508f6252a0cac57707d20ddc2ab83150a7e0f24440859d06ba143c16e828703de13a417b82d90536065417182811aee24542ec85df07fa0ffc4ef45df8bbe258c4ba8977107e256a2efc5df122d17664e985df12a9154620b87050ec906562bb83e90aae0ddc1e483cd110216740f6835d062a14fc287850705ba02140f7828509d2010c17b8d7305b20a6c68d843d032a07d42da83fb099a0bec1d088a30556050c2a8862f122a1764446889f112d176646e88a50bb2227c42e48a5926a227e226891e8bb303ec5bd8b79040a2d2a2a8c8a5145e227c4a389d110de15442ec48a5922e177c45948a38aee0fa42ab837707920f34440859d03da35cc15480b118a9177e2e68d790c45143e2bb83e906ee0f342ab83150a7e02141e488810b3a0d740f684e900860c846b983370666137427d89dd0196315462f817306360e8c2ef82dd0a1d20fe24b8d2e8bbf1d7c2eec1f51899143e16c829b0bba177c41f863f11da17cc287864705021e242e487110e0e0fec215884b089627142e886089097286422389ce907f0b8c48845df93ea177c17189f68bbf0b6414d88a30ba2174c15489288bbb0b6414d85df0c7e1964287862f05020aa42e483fb0bba20fc45189e113da26f4425892f091a2e1a451c5eb0c121d8c610864711ce1234472483f907e17762ed85dd0b9e24aa41fc5f30c7e184441f89e51146191c24b88f291471e243838609114520fe2f988a50f121c1c304883f030e2722452c5f30c8e124446c45df895223e44af829b0cb218bc15488a50bbe25e44df8a2513b22796223891e937f18542f786090eca1d6411f89bf127925e64b78979137f112c48f48f991f2257c50148f982e623e44afc6550901247e5fb84a317e923e632c89ef13ca257c31789bf109e11340a78baa91db124424b8a04916b143464248a38952240c47688b5123e23e445185f3091a08fc2ee8d130c8d35ee33987629af31dec3ba8707188218244e1c5a7056122062bb83e906ee0f3418a85570b26270c29f8881074e15dc1f48377079a03341e48557050e35ec6bc87849387185c4e14d7b850e0a0c3974d718286098c1554d6580f202ba1f1c69902210f761ee804907c50c561bb83e90aee12bc256831503da141c1ae83c8862b12bc17b89150afe0ebc1c383e9095e15dc2ab859d05060bdc5c7817506ee0f246b9803d096616e40598d1b0f0a35c41a08d6503d235d41d38219019a0b8c0358173062a0aaa6b2cb2515962ccc5478b1100720734063812d1afd0c561bb85c308f20fa42bb83c907d215dc2ab859d0b8a12bc2d983150892112c4e34c2386a22caa518c4ad09620e9c1ab831a85ef0fa41bb857705ee0f22496cb1d1596134459945c18d6219b217bc3e906ee17042bb82f7125a252a4e1c6190cb1252e1718658925b155c26784210f0a0e8c30b862f0a7e12c4256833d06ba2c1457f892d120613b422489c4925b111c2258187107d14ee51284ed14350bde1f483770aee0bdc1e6451780ca018c155450f8c56196217bc55707d20ddc26785c108421e141d3807f0a6e14ec2fa8043064235cc2bb82d90536032c0b982e31102167427481ed06ba3154646833d00420bdc143828105ba0aa43af8d770b92172c4528517146225e4287894a914b100c1fe89c2910307a46bd45c185c60b6419083e90aee155c611859d09d232341bb84cf06ba07b428383cd095a) (q (ReplayFast.packedGroup 6 0x11cc2dd854c88e7154440a8c83135a2044269880508e6201c2a8881519362fdc2f78495064a30944014c9b8aa217ec40a49ad8aa220542fd89ac987318846888606935b154440a8473100e0dcc5fb44d38aa220542fc8d7d102230e44d6880d0ad213c412682df0ca61944299852f057e1b7c31688130a8618843be877b0e8a1c1c26986070642111421c49ad8aa220542fc89ac88e7154440a84730bd2204461cc5ed187111ce23988108a9b1544652881488e715344048473100a112c2a888151afa19a4641c80d0bee26b2334c56d095613c43344c678afa306a239c24d0aa220542fc861d02be11cc23c853d0a6214d41bc82c50c9a17243168486987326b44064bf790021cce2be8ca4870b11e41c287328aa315444044bf59a3a32125c3c3370bfa10e2366c5f30d9915362a688009697328c0af853d058d279627a86068aa315442f588108aa320442b586f50c861e1c3318b8710261e24383878b0e3a18fc2bf8d7d0cb6154416682cb0fe61fec1158547053a161c252860a8aa3311c40584f50bd620246be85508deb124437a88048c63101425786df0bfa18c440a89ad85be1af2318c8091022200c22685e30ff617842fe8d7d0bd60a7430587631842191c3a48313101e0b34319862d0c6207fa4bbc15f058119ce2fe87930f2e18741fd85c7193633cc3ff85610ce51bd62468493100e2004202854c8ce712bc628846510020db46b446178c3a30e22c5ccc10f1e32122a6c15f0bb10e5e1bf83c8871f15d417187348667153414e81a117ed089e6be860a814320246be80a1101e195440a85eb072e0e3c3c48707044e25d41994227901202844078655102a17ac1cb838f0f121c1c6be862b044e154668d8606871f321465086470ace15c44068491100220141c785911aa9089e40a83970bd6203c4048d7d09d20cbc113850d0a963214405878909921c1c0d783338ff60a7468d860a865f17ac4048d7d0f2a1e443ff847b1006201c22683ff091a35743c487870f1a1c043838c930cca105c3058c5119920d3c15182a10316332a113c39710120ccc1e983d5100215dc1138805100611644f24227870e11fc274837f1a520f244068331065e13b418b8226871f3284323880d09221234402880706fe34a2199c4e90bd6202419985190ace15bc2b8880d10020e3c32384911aaa20121cbc2db0ffa07dc6c8438f89d21e2c37b838f07190cce2748333071f0bec263880b060e200a199c333070e17ac4048d7d071a14841b7880308fe20042268313190a1e243c387010d9e105c1fd85ab0bb20ac40af87fc86270b6c18987fc866717ac40486f51842321432182db091a1ff4403831382be32a2113c4c7101502862bf88091afa196c633862b071e1fec1cb80a1033206bc4058541097633645a540a1871e1fec1cb8c671012185c6be83131016150411383d307b20f6c40087ff06ee11ec4018807089a0ffc05083a705f633b2050c377072e35f43c98797014215441908333101a17b42b485898c0e1c3c26943338afa12bc2fb83330a7e092c66145518afa0f22113c313101615041c787fb072e319c30b87930f2e32c438e85830b1614642b385690ada08a45fa880d100225dc10f82270ffe12bc2fb81f503f20e74125802306660f22189c38f0ff60e5c6338d41062632c42a8871d0a1a15142c487ff04520e841134313899235041b184ad0afe202430b87930f2e0f641ed88010ffe15f41bb8313074214fc11381f503f226b401185f70497092c632827c8aa30e3c3fd839718ce35ac658439789d213d46a1438f98ce19cc405838f09d213c426384c9101a06642bc85f709c60d5c178831705f620246be847b072e200c4038c83089a0ffc3fe84170e1a1b2412d438f8ce6202c14e8c67101235f42a8838f0a2215143ff847b1006201c22683ff0c1a1d94649870508ca105c24582fb100213342be81991b3115464048d7d0ed6346c306438f8ce6202c14e8c671afa1bdc38e85510332366c2c1858b0a3614642b385690ada08a440688010bee36643ff838f011e088c0fb87fd047e096c3608c410562367616c86529b330a744048d7d1b31366e14e88091afa0f641ed88010ffe15f46ccc3771906200c3fe844d0c1a096c36187648aa320246be84cd05f635ac1ed87ff08f6200c403844d07fe15443064d6b85f61c7437b85830b161464114838d044e0e843ff467398ce20246be84f50a8219cc3ff83db1962336438e84bb0b06066428c8bf4996320246be8b4a97eb1bdc38e838f0b16023c5fa467389520a744048d7d08f6200c403844d0c260ffc306876b0eca1d8c66c87050976106412b86730bde35ac4024c67901235f431e89750bc2200c3fd880b089a0a7427a85410c1a1dac3b28cd90e3a1b3c25c84bb05f60c1c0cc87ff18ce08a42c2858b0ada0f4c658880098cf18f42f0880b10060c1c3ff82fb0a8225d43fd8c67043e25dc3fe81ef074608fc15883d305d2162a0ffc80b0fe606842a68d7d0f2636643b58cd9097613a4276880d176a07fc3974d999afa182468584e9101a1cbc2b981bf0b36166406a82349b2f321428d82b09b2b1b14383875b04ba104430547518e0e1d426c9c22b0411096e14e825a9b230b646184c8f8a8e323a6a1cd4310150abe28e82af0eb1312e2fd8c4a8f0715d43c14d8f8c0a105a33ac5230ce9) (ReplayFast.packedGroup 6 0x141c035836706c60aac655862f0b3e08641d38d1b1ad6249268dcb2d16320e2c5274cab895e12b428085b30c6e164c609486d90da12bc25685010c5e346a436c1eb1b2120f600b80a48ed312b4257886d107a0d943b48cab0a0d366e1e2833a99db206c2768818985f09fc440476990da20f41b28cb1059e12b4259856308c235bc0348147036a1da43178b470a5e12b46cd859b04322bcc5418abf19da293c12c816b10311da616784ad096621b441e836508c201a40da84590842051c0a085b30ac618dc25884ad063614d43b48c2f0755369e01d80371515368e1758ada8ed31da429b83f907e2165c1d78221014a01f403d8adf154e2a4453180c505ed20f64368cb1059e20f4035806d06ce0aac6d1483d90da32c425684af107a369c28085911a36141a6d3c44d1666366c6d38597166d369e29785631b4d20f61678cb1107a36a46d58daf0c0a12c4256831b0a5e158c6cd82310b3618bc5778b1303ca2aec25b88da9b5f2cec6d6c62f168d36ae43684ad095e36aa6d4c86d196212b42578da9166636ae28085911a3536a6297856309d2366c1188da78b3618bc597483d896212b418d84af096606d42838da716222ae459984b7030e20f26d3c4af095a141c2258da70c5e367c155813f1b4a26ec5a34da7889612bc25685071676181457789bb055604fc6d249bb895a12bc4dd84ed137136962dc85c30879368e6d1862f1b3d368e59d8da1965e18145774d9f968e366659b860515e535ae14e8af290db32c42b18d6b10da366425784ad0a02366c5a34d998a5e12b425785990b3e08c41b4850690db35ac65882cf0a5e12b425785630c5e366459d8d9b0b3a0864082886d1019366e6cd818710d121b6276880a90d312b4257886d09da21a26cdc4ad095e13c427a818710cd366625684af0a02164c1b485071b2307b46094d6b9a3a18bc6b4cb27094a2cba15bc2b70a4211aa6aac4ad0966079c0da4d439632104c59b4d4181f62a0a3cbc4ad09620c6a3b4c05b00ca034c06a87688f271e4c3cb806e9a3b2cdc2528b2c9a3708c40f68ae299db14bc25684b10b32166c5a38215157e12dc58c8ce187320d7c18c4cc983c20a4a658c903194b061c4084b6b805e2daa439c4ad095e21ac43984eb10dd326e0a1810c991729240b58a7c98a32bc41758ae0985f08646094c25895a12c41b0831a98272bbc1758ade820b29240b5816714fa04145534c058a6a170c25684af12ce24cc42d8a1519421e1c36782b30296053c23b8a0493bb034c4ee4b7981a60fc25b8c5b90b8a12bc2598069028e070c14b4b698f8214d42e189a508f21f8e0ae815919111f062dc852f0a6a170c257803f007a010c3f1844307a21f3c5b487c0964307940da49a58c7e268c4d24ae395e60bac5714a9396422cc42138a9296df07740e14b6b81c601f46444b6989363382517c5e10c791fb62b585eb19091e0e2f28b788dff0d7437f4473806e11cc5b446718ce2114a370c351093e0ec419386e107bd1d7e1a382ef08260cac22a87098dde1c6a37fc1e119151bd630284b70fd91b36178831a8ce7131418d4631828210d41ad845e8aa30dfc1e6447380722dac147828916e20b9c5b742bf8d4e1a2c07e4193832606c2128c0d1189907ee12881fb057d0e1626681e7098d04160a281048667173c617432f81a203541d3431382be0b040ff40a1814220420ffc15f03fe0b1a160c5c7070907fe29e81fb03fa1d7a050c631102a202437a81ff100a11cc4078d7d0896093416e80a1053a1fec18986590aaa0b2c2f182c10c7a057c40385510a320dc419786cc86270b9c60240a19afa18c440a81ff100a17cc40486f50896093430587650ec6198c61086430a1a0c4c310881301421164609431383fe201431888150be61d8c61086430a32191c3b28c9306260b04403814b080611b2050c0a10fe635f4318881503fe20142f98c21197620342ff84af0c86159c37f8473101e0b2c31687fb0c2e0fec215832109c613a427d833310150286239880f0aaa0b34050463188e6203c2ba8ca683ff07fc40444fd87fe126438441ff900607fc4098d3b09fa205437a8d7d0ef61dd43838c211976203440885eb089a190c303857109d2355c40044fd88e6203c2ba82278bf232920ffc473101e07fc40a86550f0507fe4088473101e15542f58a2f0ff613f4166829d044e16bc2f0862d0c6607fa113ca2f0ff60a742f588090dea089c4068c511975089e51787fb053a17ac40486f5095e18c440386df0ce6200c391844d0e0e089a27eca2f0ff617ac40486f508e6203c2aa8d7d184a32ec321880d0ae220046ab84e909f613f44058c9b0c72028419987f299370cdc2fe85b5170e110c641c14108c130963c48707145e1fec2f58809053a3092517c8090dea11cc40785550596178c31e8803089a28bc197838708fe101458186de945f1e4c3cb8cbb1aba203416c85fd145d0cbe2f58d7d0f121c1c113860705ce0cba628c7890e0e309668d822697ef0b745f449ad9a76200a2a8c4030be611943918c950e0e1e34323844b09a70b9c30544958aea193a239c551102a0b7c2398495100e16ec2e38551102a194c299815f058d125624a84d30aa220542be880109162022269c4d3102115363108c7118a1134e404847307f6154440a8803092a15f440083d918a20fd61fa8cc8892b)))) (q (q (ReplayFast.packedGroup 6 0x14dc3ef806f0252062403e8b6b191203a40a48459084223b41ce82170a762dac5728b0514e62bdc5438afb03b20d3c01b80c7114619820c4c1290ac6041408184b1095a16cc0d3831b127214dc3ef85c5096608940da825504f2038c0a28c8901062b945828af7147e2bfc52c835503b200ac05f8605006a06223efc031005a08920d3c9390206158c2d981050c7a14dc2e284ad09660164030806700d601b41a087df0f42069c4378947844a06d4495827890df085c5b585c50b6609dc435cb0515ca1b8443541a78f4208045828ae503b204dc437821700fa23b45b58ab119120e841ce8d830dc203a457b8afb150e12dc0638037034d21be4958d408f4314dc2e284ad096616cc111821f16d61e823efc103020a2b9443781050fbe209c03581030b66171454e8167147e085c13b810c8fbf251c3b4c1051272158c2d98639160a1da42cb87df15f6128c58149a9817e255603a8098928f0414081892c9273040c2b185b3020a18e425684af0a02164c496cae510df0bac56a450f895a12cc2874867828a11823f0c10704f10a5614a82788f4309e40da4295852a1e7e09e89c88cef19dc4a346e194e609645584189995a1b2c15241038f3e040c25784ad03da141c1b183690b66158c08286390a0221a429b8593043e099c111835d00ce018402c8655189e1b840c485c30b720a1421f852f0a6a2c841e4886516d22c0a370c5c30b721714413807d11da32241c380e9053210fc0ca86e08f3f040c25784ad0b66158c08286390a02164c14181888dc31e7c5378a7914ee29d453d8a7f018a0bbc370479f95f62bdc57f8af91606104c3f0418995aa0ba457a4181873a0292081c1030ac616cc08286390a6e18f455d852f095e12cc100879f0f4216740f4821704661d840c087df0312062c43382550556051c590486b895a12bc676881c905b12b425889ba8b83074c0e68aac834f17040d3453b805600a4559418586a60d3c5874181895a12c429d814313760aac12a882d03020614433cab115f62b0c01481d306a600e4430c18f199920b625684af15622b0c57b882d096e285c50a84d115f120b65588afb15862bfc01481d3018e0d4c01c818f0272333229dc6550b72170c2e284ad095e12c42d9827d104e21a415588ed028e04fc23d8299032a32ac19d843f164220b4430853b134a2c0a430c9e91352287c4e3849b01f62d9a416c4ad095e24e449984ed12691e8629b8597073a034c10f88ed10da099c12a87a1104f29cc0b28a9c8f43034c052807b11da1f7c0c4818b14e62b5454e8a59004e075c06d803501fa1a243478681195a35941a083af16f11e7e0828b0489e7050c49541038ac616cc08286390a6e2aec10082250446079443682670b2e095441384b30ac6041429b822503ca12bc2d986391576088c0e1886d04aa165c1338535095a12c410084f3070e28c418d834106c235040818b050fbe2c2c098879d0f3e12942268a4515921e844e9479f895e24b45658a470f3e274a279c4ad09620c72081cd41160a1f7c58580270262040c347868b09e61e7605f80c7148913ce25684af105a21ac3ce886709e632b2416c82d10de1e842778cac905b13b427c879f0cd51f7e3ef8860904f12cc25781c30a6a0e9c6a08827149a2c5c595838b0ffd209e6a088271b0629e45878a45159204c41a780bf1059209e6a08d83018e0d4c4138a7514822b14098882d80720734337866b0cf220a63458954904f3504256882910b6209c251838b149520a61a980c7095e20a4430886f0f4220b42778a6890530d4c06384af0fbe13b427c879f105229a60c4838b060e19ac51a868b020527ce00b810693770e8418e48738b72170c21f84ad137629dc5408a6914ea29ec5358427096e21cc4fa84f113e526ee2e185b9087e2c1457c8a8715ee2bfc2138413137626f26c1c027005629d26b5c7691609350651f816b14e5287657d8ac3095e2c143b48ad515f2160426881871439346e133886c9a1b2cac2528b32995701ec05a4abb8ac616cc0828abb0c71304e57d84a515fd301657d835306a22cca594c581045d2aee2dc852f15752c865908b2509422ca2590c4a509462cc2585ca7b094a29e255dcd830cb5285e0a389fb86b611824fcccad0d5606324f8c165153d26662ca8d0c92cf1da45a3486980d621a24a4c58115bd21ce25684af13e227ec27a89f88ed312b4257876890d301b415547e18762108c4cc46e188461b823b4c87310d213c427a88668cef13ac4a4466d8cee0632084c4b304fe06d40348109110118de1af879682ff12b425781ed0a0e01ac15541058ed232c416682cf0a6e12b42b186370cda1f7c082886d044205fc0f4862f1ae21f8425789351a82271a436c4ad09662c82082ccb10ed219b43ef8637059e12bc082862f1b3235bc4368935053a28f40b58a7090db12b43f0c4ed11f91f7e25684af10ba13b442d4105820a3682336c86d1b5d18de436876919620b341678563043608646098daf0a5e12b4257817f0c5e166c0cdc19b142a13d450e419b89da13c450b417f895a16cc31b817f09da13c44b38a170caa14ec16d8c0482ff12b425789690fbe1f8450a893510ba13d427b84f902fe060c50e866d0caa1adc50f82db15762c2c0cd8283037a2b32609cae30c5e304a436c76919620b3c2978535095a12bc2b1850110da) (q (ReplayFast.packedGroup 6 0x1a544b1427384e60a361a1824f178109ce5bd812b004e093c5e0827308522f2a145c39d179109ce1778037009e035c089828b0d2e1a6c26786bf0dde32b419380b7075e031c5e283f30b222f3a127c01f1251067e0958037009e005c1b38363178a2f044fb86e3169d013e0cf8bbb03b22f340e88bb303962edc0e28ad515b2013c07382730b5e093a027c19f1776072c5db81c5003a013c0e1424b99e2247a027c01f033e2eec0e88bb303b22f344948bc116f6072c5db828d1736012c26784df1786013c5e3824b084e0a7c3af404f803e067c5dd81d1176607645e689291782072c5db84df17860bbc2678459051a2e6c027804b01ae1084145c32b0dca1a7c089424f803a070c1278d7884970bbc027804b04960eb420984b50d1e1b9c186424b884e013c02583ad08261a2434786930dd61b9c36c824b08a5097e15f818c833f005c0098011003a007c56a8ad904be2ecc0e381d3176e2f34145819f09be1a9467886ff16ce1314425c1471575131656c8ad504be2ecc0e38bb70516093c00b801d0022004c00f81d3179a067c26f86a519e2172437f84bf1782178425a80d7051a2e6c0258421098a044a0cfcbc304be2ecc0e38bb70516074c5e6824f051a2e6c027804b038a035c00b80130022007400f8ad515b2067c0a383690522108467881130b921a6c44686ef17820bbc19584cf0a0e2d9c55d419f9786067c5e3424b809e0714177832706560c2426783d50a0e0d9c5e2419f81ae0a345cd804b084e044c34b86bf0d16334412f8bb3038e2edc14581d3179a093c1258c6517820bbc425804f00960eb4209819e98cb011c00f8ad515b20d8c18d8317097e0e1c63285c916f603c45d38bc909870e845a7826b82d22d0a125c25f1766071c5db828b03a62f341468b9b0096007c56a8ad904aa092c2f2826b16f60eb45e0826786c60c6a12fc28d1736012c06b801f04be17fc1458601176e07345e68291178e1a945e1842702261a5c34586bf098609541338b7b075a337e4948bc08987013c0e2801d036a12d42618bc105de0c34209884b99362dea352c35d0679131666f8bc684bf2b6456a824f0d4a17240e2825f051a2e6c02580d718e62f1c088801d038a06d42628bc1096a212c66fcbc90d2e1afc027886f16f6104c1878387090d1a96073840901e22dec5d386a508b22f1a669c16501f91a96025828d1736035c08886950d4a011c0b28a03831a12845e544c187420292148c14706d2117a147ca030d110a360e28ad515b20a3c5dd8289051a2edc0e681c7179a31ac5d9428f851e2b5456c81cb03a207645db8bb3179a0a442608a24851f334c5dd81cb176e0a3c1738bbe99a7337c5e68cd3038a2b5456c82890bfe2edc63581c71765334e6698bcd19bf07340ec8bb705122eea669c25501c22dec027804b038a035c00b8ad515b2337c51285e519a6141a66fc0e101d616bc146827899a7019c1ae836706d20d8c5e18bc5178e2f0420981010d1e1b9c1e78ccd870e0e2c0528b4e98d703b400e8a2504be19f2602c41316d30c5c5e04b67848e353a178c2f106ae0c5a5a1c0750135274e2fc89d295f304b4669811295eb02e40574ac380f6032c0524287875e0f145e182ef08520c9a140c2870502172255dc1ed05552ab603e875c950f038c4a14979807625e2537c011002601ba134cc65020d097e134825f0b9129ae1a283b107bd20a6668882894d3018c0338460946300dc09586610d2a252c0894a1d87420c5a50ac1ed0a0d13962bd84e4941b01fc040853e93eb0edc057492986c624a20c9c1db03250ece1d980ae8207009c08149e9804e04d41a88102878f032c62643c187820f1c29f43f986ca0fe24e9c57d0ca527262e686208c8b0b6c0f8864492eb0b3c4ba497185e60c72371c34100ce1b8c1e783870149251e06d825901f91306260827e8d6f1adc0de4943828a041a4a0c1c7031e069249fc1ed03ca1322042c085016924e60c68c6b01fd0fce1b383f30a0a0e1c6a4491580560d34656487386be2452056c079015921be1358c9a9097178c2f081b48fbf109c54a42bd857a070a3d0cb3309422d0a3b4c08319111b8623f863c8b831b8457245938176297a29dc12b01b204420d3c4ad095e24fc4a184f1128106160c28b1706962caa0c4c5c119be2af20a4c5930a01041609c813114f5040e656868f01fd014e0828103125a05242e28537020a014c16284b1095a16cc0d3831b1272040c29a821704ee1da44138ae51ade2c1454e8ab115ee2bfc25b860512e2053c5068c27109627d20a4c053020a052454e8167147d05262b181050a6e1da41114053820a14dc2b18053029208940f182228293158c29b810500a60af40e2806900ca015c25884ad0b6618f40d3831b12721f7c29784af00fa23b45b58c89070e0e746c180e908c205240f1859d15f62b0c6028c13018e00e453981310cde1bf41ef83af067628720a4c5370b72170c25784b1043e08c4439843d0679014e25884ad0ac616cc082863d034e0c6c49c81030c7217142598149007e010c02980550a7623b4495839d04f211840da88730caa062229dc0550026158c2d981050a6e171425684b3044a1f840da418996421f043f44149895a158c2d98105020614dc2e284b30f42052403180d1128d05262b1810502061e8425884ad0b6618f40d3831b1272) (ReplayFast.packedGroup 6 0x5dc5e280c706a6046c14f82131735046e0068bcd02ee2f141a980c702362f0c1ad811916f6009c027801f040e0ce41d7824f173603a40a08ba714de02c45b680351a7e3592127c0c70785087602780d7042700dc2954207818e10d45cd8bcb094600dc4fc417782362f0c00b8177019e257a0bbc11b17860d6c08c800d179a004c008820700de05045b680bb006a2dec0bb8147177605045cd80ef01e2007c00b81bd06b6009c02780d715aa2b6422c84210866045c2e486970d361a2c65680fd069e09645e086731765081e03189fa823704640068bcd16f6009c027811b178a0d941038b9b01d205045d38a6f016e033c4bc8b6d0d0a35941dc8bca840f005c5bd811b178a06f41b2811901ae004c008801d15aa2b6410380b7017e02ec0378b4f02222db40a3869717761a2c07e825504b22ecc10e81b104260f04655420796f600345e68349007604641df41bd82d62d3c5e4818381a6060208dc11b0282060c5cd411b96f6009c01d800d179a0d240278119018e19ac35f8cad0d1e035c00b801d023629bc1b08bc105de333418584b5096e060c5d98b9b036a03a412a8cd3174d060e01d804f001a2f341a4811916f6009c063875e8237019c08d80f91735046e0068bcd06922dec0638027009e035c518411982622dea07cc12508bd00365bd813101f204645d98b7b001a2f1c1b484610282051c5cd8bbb04b2035c03bc28f01f9003603b80f916f6013c06b801f020603fc344868f0d661b9c08d8387033e2f041a683cf061e0c245e184b5001a0d7437f8507176e133c0de411b96f603e40c18077003e040c41e804f01ae02dc06989e91789040e2098bc117920d8c50e407796f603e40c18b4f00ee081c1278bc7026a0afc06b80ff0d1e013c00f811b017e040c4f48915068e2f145e08bc3097e0ce428583e906310afe02780d706820d9c1868102823710845a7807701f2035c5bd8207049e2f1c09a80ff0d121a5415f8a6f0236044c5cd42bf81ae04d407f868f0306013c00f80b713d224545e28bc1097e142c1f68318849f035c00f8369111a2f041278b9b025603fc344869502561b92127c3690306013c06b80130022050403780b70262040c1a186311785081e5bd8ad515b2081c095813502662e6c5e38bbb049e2892103cb4f017e2d3c03b80f901ae2dec0c1804f003e040c1a08207070e0afc1a68b68857f2dec07c8b4f00ee081c1c3818301ae013c081834101fe1a2434a801f178e2da41a0801f15aa2b641a18bc313da28943728b9a84af0e1c1a084b506060c645e042078306035c0278103068203fc347867b0026004400f8ad515b2026c03a8073174e2db407480f101de2e6c2e48207178e27b45e18345178a033c037814717760b9c0b98bbe840f035c0278103068203fc00f89e9057e2f145e183c509ba0cea03bc18301f204645d98b7b004e013c06b801f15ae2b4c56a8ad9065a2f1c09a8413082a10445e08bc906c60c6c18b84bf070e0e645e280c306a232b4335866f0ee21a3c66886fd040e080c07e809b04ae01d403b8ba701e203bc2e485e9094a19d41f3856d07bd060e01b818317350cb607c811917660cb45bd43f1944a10dc22f432d86d20cb46418b9a865b04ac06b832d01fa095412c884b17750cb6371868881f304645bd80f90659067e1d08bc881f303e4013804f01ae005c00f816502d62e9c5a78bc901d20eb45cd8037033e0e7c5e38a1d17820fc45e2834b195a1a6c08b842108b10fc6069839d0bbe1d721cfc413180a0e845e0432d82322ecc5bd8017065a0a7c5cd816502d62e9c5a78bc9073e2f1c1d683f106a20d345e28bc1073217721f8c12b078700dc1dfc027009e1d7a1d6c0b7018e23b41ce8bc4873f04ac06b84610dca051c34b8bbb0d160964080432d833e2e6c14fc0e902ca2e9a0cfc369178e04d41ae8bc30682035c14f819e85230da4230424f886e0a420c1c01f007600e45e18bb7024a0d7426f833c8233007c66f81831736004c008824f065a2f141b3811900dd0cb60c18b9b01d22e9c5bd80c7073e2f1c0a0836906590e7e06381650262035c1d6424f96f6060c5cd80e9174e0594098824f01ae019c03180b7073e2f141968bc7075b104c2528938865b2dec098818317362b5456c824f01d62dec013804f003a18c422f8bc3084210dc01d8a2518d62f2c330867d18b60ec437584cf06590e7e05b806300ce03a45d381650262013c06b80cf16da00d4081828d882611845e3424f83062e6c1a0828d1786093c5e0834d178e0504139c43508b5060e5bd80d7002e09cc5e1824f1782060c1a58bc517961a0c1f9812b069a2f1c06b801f06962f145e5835d0d061b9434d86870d2e27b40248017003a2b5456c83ad169e08741cf83af077e0f0c6b2853f174e084c07880ef0362353c0d9439f86ba007400f833b09b223e41f881b304260e7a1d6c07307591a0e1a58bc5009204ac06780d316da2d3c0b58073075a1a9c3418697031a02bc2478116875b05ac0248cd10d16026c18089e0830709cc5e18b7b025600dc013804f075a060a3afc6610dc71a543724183825600dc013804f01ae007400f86e50d2e1a6c3458cad0dc606d412a818301f91b9606b81108dc70d7406380bb178a2db41e288f8898b108408943f392be2db21d6c0d7016e14aa186c0c317890afe06b8689053f))) (q (ReplayFast.packedGroup 6 0x2f1c01c8259001a04043478693195a1b642298bcb093e2f3c5e28bc90b2227744e88b4f078a02e45b6400d8012004c5e681e1176e00e40528bc301f22f1c05380e700222e6c0708b7b004e03a45d3806d009e007c0068103180a19ac5a7838719a209aa009c0a51786029c0738011173603845bd802701d22e9c004806d009e035c00f80eb178e03b45e08125002607940ed8bbb176e181401c8177001a3014335838717923344261401381da2f0409280eb178e02945e180a701ce00445cd80e116f6009c0748ba7001201b4027801f1766004c0068c05070e2f241d08b4f04d619e4346866f128e00e45dd81df176d004e0768bc1024a03ac5e380a51786029c0738011173603845bd800900da035c00f80ff0d261b642298bcb093e004c5e2412580222e6c0708b7b01d22e9c0048065002e05a410340ed80222e6c09280eb178e00445cd80e116f6104c17d84e9014a2f0c004806d003e03b407885af137a18145dd81e51766132c25b89b881db03ac5e38011173603845bd800903be076c5dd8bb304ea181412c892e81d7029407c8bc2814f00445cd800900d201b40538bcd06aa09cc5e340a7803e00445cd80ed01d60afc5e2804901ce03845bd80e9174e0024032804f01ae005c0f081e703da2edc5d98bbb04b203e45e380e502021a3c33d86af1b0a2504100825704d60d345a78bc10736029a07cc0110c622e6a052c01117360024034806d003e2b5456c80a5068e0d0c1a48bc717822f3444683f0814b00ec0738011173603845bd802701d22e9c004806900da013c0918bcb02ca2f240528cad0d560634250811a814b00240328017018e02fc0528bc481cf00445cd80e116f60024034806d026a03e45e3401180220024036842100d2039c08dc45f178d03c619c84e5067903be078895a81cf092c008407980e601e2072c00900da007c2098c05049e2f02052c181169d01e605c809a802300dc02780d7003e04b40088ba701e203bc0718b7b004e01e45e280c7057e33ea03cc011174e038c5bd812d01ae005c0de81170d2e1a2c07f80e7001201a4036828c8027093c18b401181ae045c34d86ef00222db40098bc500f2012407280a501cf08745e040e58012019400b80b4814b0a1c5e5407980262f1401b812d01ae045c34d801116da0024036804f003e08745e0802b195a0d0c1a78bc3179a0f1419d84ff13a1004e01b812d01ae045c34d80130d2e3344004806d009e007c0638bc900f22f0450e8b4f02360c5a03cc02b069632b2009c00900ca013c00b801f02ca059c5bd8b4f17920394073828f014a2f041ce802b178a031c009401181ae045c34d812d006e0024032804f002e007c05d801102ca059c5bd8b4f17920394073828f014a2f041ce802b178a004e15f8cac8023035c03c8bca801300240718ba7033e2f1414f8bc70022034c5a78167028a0a2c0098b6d01c22e6c06b8bcb129601e603c80bb025a0bdc0aa848b15f10a7e145801316da02ec0cf8bc5001203845cd812d01c62e9c01b804f01ae007c1818bc3179221cc5e0802b069a2454330869b0d020a7a184c3af06710c0e0098b6d017600240708b9b025a00dc02780d712c61a6c48a830317810a2e0098b6d0176067c5e2800901c22e6c0968037009e035c1ac836506be2f0c5e38bc112c6245434d4013833e2f140678013169e0a2c56140138012067c5e28011178e03845cd812d01c62e9c05f81670612280a008c013002205141b2806e86130c0c5e0802b001203845cd812d006e013c35486ab0cde24541a08bc7028a29ba181c19f178a087600f88731791067e00480e11736039c072804f01ae005c00f82bf04262d3c10e802b1782067c065828e833f002406380e1173604b40718ba701ae2db40cf8bc307c60c0a0cfc21d00562f0400f8357062e08740158bc101ae013c00480e11736007c07280e7057e084c0cf8b4e843b007c00480e501ce0afc06380e1173604b410e430380f20eca15fc34106a60d145e682bf1785084e01280c7025a084a15fcad515b20d2c1a88bc1178e22344f685c8853f359408983af08420ce2103c28f169d046e1c38b42823319b404d401d8d4e0632004c121001100362098bc117920d5c178839f07320c345a7400982362f1c08c8b7b01ae2e6c00e80091782104c12588a4801300745cd800d179a046c5e3811916f6035c12588a506aa0a7c12580370012081a14fc24b006e009c02780d706be2f140638cfa80132f241aa8027009e007c602839f070e0e645a78bc5017e12944fb8979195a1bac33c86fd0e36026c1f38457001213c4195420797920d541258037009e035c00f8bc306ae0bc41cf8399169e081c5e2428f89822f22127c399179105de07f871708a900765cd8037001a046c5e3811916f600745e1842702ed081e44b89f682ef2f345e38355002e05ac0de8207169e2f241b58067098100765cd800d179a046c5e3835502322dec00e835906ae2f145e0841302ee092e2128bca82ef2f2c24f845311461c5200ec11b002e004c008801d049605da103c027009e005c00f816502d606f45d38b4f17922f141d6839f094a19c20bbcb9b02ee007c19c8037001a2f3408d8bc706aa04645bd8027009e005c34d8cad016e031c5e283c516da02e45a7828b014905de5cd81190dc9046e08c800d179a2dec013804f01ae) (q (ReplayFast.packedGroup 6 0x32d2228ca0d015105a63ba87210a1a0ffc3bd87010efa1bdc0b4444f889e11444fc416982d2357a35ec5350b9116a616e8312858714742d482b084930b1c161824905ad1a363468bbc861712dc18546b382be321a355c1f104561d040b381a88d4f310439083ff0d47053c235457982ca1062273c0410086139a08cc2a30231135626a85788d270c1c20e468d85ce2f4208cc075017e059c08c425f81b604c412f4683804e00ac20e467f89d219f645488ad1aae22ca33ac4af121113560a5845d849a117223ac2df09a908e6171823886ff0dfc23a4673845619a22f4c29d0bd1082e0f8820b05d21d02336c00f0d3519a604b823709b313645a8464f812e2d62318c4450ea9185e6bd84de82db025c0f8814f0b9a05b439280f50d7630b413d4613829e173436b82b48bef10142e445a38ba2168a26ec4dd191d140e281810c8beb324c367846b88d6148415a44df8ba2137a15bc2b70d8117a611f8d668bbf0c1c19945dd8012041c5bd800902ca05ac5d38b4f00fa058a26cc0ab0152018c00b807d020e13622eac2b5029611d2289c5410976144c39b85a7056f1c8462082b68ba70bec07a841c8b9b053c28645a38bde1de212ec5a704b9142606383c686232df42848b4c85e7098418b89df09920c441798d090bfe0eb20d0c547034213d428984bb0b4e1b1a0b6c50d0d4605b22c1c5d1060e0ccc39f841c8adb15b427a8541060e0f5c199872d0b05110664d844116f5162e5f08c9b17090db611581f10e821b4c36886bb0e0206a40b58418811f053c1ff822b03e21d0436986d10daa1aec3808c95035211ac047836d02d60eac17d841c82d305a420e429383720a6c1494587889210622bec5d11b2915e61ff837308d50e261c48586862f277c18b84c8851f0a3c3c183ad05e60c5a1b1c28f0f060c5e1b183168abb17946a645598aae315a105c0970aa6082a034c06900c608d2295c5530a45147e0f48234858b07dc12482c9058914561648d2c88bb0b7c22e82c68a1b0ffc28645138a823152286c37108d5142e56180cd139d142606880aa89ff176c2a084f507fe0c1c1b884b91b1a11aa26dc55d098e136c26441ad835a008a26fc5ef0892182a26ccb7d02ca2ea225ac043066a008a220c9d919690e1627884b483c306e422041b187fe11aa0c9c3d71789047617884c706ba064a045c0d504790086643815b02ae093416682cb0ab61784256861d19aa185c0458021081e11040e0811c83270e1428484c68117156c2f084d9006612b42e480ef01160bcc29f840f03620a4c0c981e118ed06c62f0855b127e06c41558c77023e078414c44d5986214cc60d44078bda15a427884d50e1e18220d4c547041504761268cd5095a185c26f84070062064c0118293053206a408e44e58c260ffc3ac44df899213341b18c2b1a12332208ec11d055513763a886068027174400944db835a30da26cc4cd070a06c2267c5570aee0ddc5c783c9061a0c0c1d344cb86ee155c5c7830d0751130e03e80a8896b323c3a3874c879709241e580e3187a0c5413c43cb84921d3c0d9806903ca1f82058c0b1079511ce6728775188230842ea8549197e0ad42d3851b190911c62a485d50975117e2f585cd0dba1b6c3318c21116a18821c1c40b070611c222ac56b0a821fb427a8baa8517193c299828a84af1dd428d8256886f10143aa443383ee30c220ac3e10fd90df6257837c882318746ad43f3826224e21f8c61d19e50f8e0218cf682ab0d540aa43cf8bae34ca1e3c0dd15f100462f580108427037410942af8a3e0aba1e1c5150b450f062ed8c48877f04cc4a343b3817a27d21d6c4ad16cd07860f084da873f17b468540a5859602921ccc1c71b090cce2a0833286c305045b8435782ce26a21a1c1e31b010ce62f88756865b04ac3a9432b8be21d2a18dc5750e690c3e05087fc861b01ec1e34085819a0212184c03508e50c0e1ab86cc85ef032c65542bf85c6319a14fc5f70d790a3e2f28d38851b0d5c636428b85be30c2143c2cd05f109ce36a826b992a11aa12dc5d304b509a666087810c45095e62082b0849f15d46b0424b85b6053c2c582b4843b14342898784840f0e742cf41db83d21c9a0dfc3670b2a07ac285419f8286067a0dec0d30155067e43782688303108c24f81810e12114a0c0c42307620c9a0bbc1b11a8a06ca043c0cd016a0214043415583b204ee09d866e824b15642ce411b81a2013a081c0b900e60edc25189f50df60f7a080c0d3073a23b207cc57706ee155c29f40f18a9e0dc41c640ed86de0e32075c4b1095e170c2dc843901cf0d6419d40e58afa15e446840a78ab628ba052cc5d0bc614b431e404f80fa3132009c5f5089219a2008c5cd0ecd0036656871b08ad0026004806d00d20034210811b001a10840738011173603845bd802701d22e9c004806d009e007c052801301ca30142238bc5070e2f241cf8b4f018609ac33c867f0cde1bcc01d83df06122f0a052c347014e2f0a009c00d00262f0c2118bca8027003400f8013001201b4210833d037e0024036801f001a108419e85ff01e1004e00f801117360024036800d08420cf426780e701c22dec02780d703c2079c0f68bb717662eec0c78259113e0402006c0e700222e6c0708b7b004e0024036804f01ae02945e180a700262f340f081e703da03e45db8bb31776) (ReplayFast.packedGroup 6 0x15b460141f98042196424085e1024e2e8c5a08b3f0ad2155c123860108420a5c5f382a3022a1a6c3788c1703f215dc1db858f0bb90ede1c383a9181a0bdc1d6c3dd076e2dd20fcc0410aae180429f81f903ea33c422183ad06061bfc1d582110b35178615682d517f517765f3858b85d62f6a2c1c3eb07da1184674806e8adb0b6c483429183ba08d208fc11f052115a62ab8033005a0adc3f387e50fb61efc2f584fc8ab715c45fa45478eca137a281c5f90ca100864df824f0cba008423d8379183a140c1718513998a239c4668013053e23fa281c24f120113fe49d848110c60a7426ec0fb17ce326c5cc44758bf611d44b044d984722f6a010c24f004111d616f865088cf08dc5ed4021804226fa220c5f905b21942219c5d10c4510c62f18cd685670acc450412587d20492207c93110a2276c1fdc3fd08920682113c22712c10db61f484ca85870b0c3ac43178296119a179ccff0c42153c44442b787d209761bb83a681df043c07740218012061c01041a18ba20a7407d84190e1a1c2c364876d04b90086403880f07ea131a004c8f31202002401080e590122284047c14f07fe174411f82b70bd10086004865d0ba203942248021011e0682170c2e916f9068632e8237034218bc450829d01f608e45de8c9b16f908e6115887c834308dc23a8923110a0a7407d822b08822eea0b1c14b047100863cc879b102e208442285f9049a0b7c09587f90342216c2f0841107e20082095c2cd08650396047865d046e136431782d1049a0b7c072411d853a2282072c6c717fe0ba45ea408f8ada1972004c08f0012039447b40ef85363182072c0090cba061c22685d101ca1fdc26e8d7710a9039612385fb0bc6186402982cf1b0e140c1fd831710a500260048187101d00261ff844d0cba17441fa80ef0bf600240a7811d0e0a13741b680e51b39047612385fb0bc6186402982cf0a060c5c3734009889a0fd41ff865d023a058c115865d046e00243178bd517b229a42518bd306ca15a2004c5e304aa2b545e380091b0e1164218894317362dec03bc0d9025601da0b1c2bf0fe9047612385fb0bc6186402982cf0a060c5c15f883281df061c1fa865d05e60afc40f408f823a0b8447989010cba1744077829b1012058c123829b0bc6158411b887d0456103c317808f05b21a320b1c2470bf6058a207c1f10a8e0a6c13b81991b261ae417386a682c719742f182cf09fd03be1ff85d11012053c12385fb055a19742f186190a2608dc43e822b01de18bc5dd82a90bb903be2fd861917522b7c07781631b0e006c04186cd081d144e0a785e300a60b3c28188fd09ea144c0cc8277033e09f2281c55d033e340a170c65d05c20bcc4b544ff85c60a52170c65d023a0b8431784d988ea22c2170c65d05c215844ba888509b211244ac85f9088a0b8c15f81270d9a0a7c329843b061a14c414683aa89b3174426e86d685e70b2c23a411d85e6047426c8187100d097612e860a89b3136433484d9089a13fa26cc3f5030e131e15f88008623061c187411d823a23cc46085d11012173439186c50bd2228208ec90108fe197408e8825124a253414e80fb0b160b34444822b0622326c65b8b7c86232ef42818b80823b11fc32e811d10a224c407d856d112608ac04b84d90a060c4208ec65d0ada22c41ff85fb08fe197416f811d098e112433986191106223c14e80fb13a6160c1f7888b112a0f5c2568be5033e2e4a263c3ff0cba1b8c33985fb1106225414e85e10ab6131c39184d50e66222a08ec2df0ba21fe440b81a110b617842ad86d3088a112408e88448da7174426e829f10b915b6458824d05be0b3469842f388fe19744ba82e105e60e14226856d0cd3061c415456d89fe061c42b44ff8dca061c15f8834870b2634503889912d6217c105c14f0b9a1c9439486bb1982082a179c65d08fe25d42e8816d089a0e14179888709ba35dc4c442f3870a113432e85e308fe18642e883db0df613fc26e856d0ab6029c17982bf0da60fbc22c8c0a8adb35dc50544ff88fe19744ba887a870b11fc1fa8385030e0afc4114385889a19744ba83db046e1c141158bd50dba2f4a0b6c47f12ea178c30c870909fe156c05382f310fa08ac0b688510cd2261a0b6c8c103e2151c2fd8615048e0dc40b683851a96217227fc8f3118223f427f856d029e0afc418470988fe0b844ba894d104219cc44242e185c20292382c87b07ea0afc43c4569857e0fda1fac3d909160fd436d41a1853a06822a0cd070b450c5e2e884f50a8215a4306829b04ee0c5c13c45698ed61d9466c8705097610640cc80f504f913762b484f10bda13721c2c4ab0ad20e1237dc44d0ba2177c27a86e319b216943b586068dcf0afc467411d85c6049c14f811d08751b961ea848b0e3e1dca266c0330062133218bc0f50332106439f84ba835b06b418b46e38ba20c1c67385de8dbb0fe41b28d368db7122c67146d79aee25a2263c5d10e021c1c306860b09d2169466784c687830ffc1e046d385c617ec14f8c81024e047463f46cd85c6049c0be46c788b23204301c8691a1d161e1fe858684bf059412f45d783ee1aca2e9cbad060e363a0d7c1af13be174c2ae42178e02175c30784a9175a0c1c3ad8603082d04961bb85770aae112426f85a3082e106414d84e905f603d409283a70432085c13a46bf827e))))) (q (q (q (ReplayFast.packedGroup 6 0x15542b18899112a1fb43bb85de83ff023c0f081ff04160dc40dc82db004207c42a98d89107e159c0b68901188e155412d863917e6178c18389328497125c68b416d811e07840dc88a10c7e05b20ffc1b905b624c42f181ff188e18e450285550ac6281c134889283ff00840dc81ff1261082e0dc82db0bd60084492898707fe082c16788251112053c0f8874104961b5428c826a841700840dc89250bc60b6c1058c470c72262c2aa8563131a2224134c22b08a9082e01081b9124a07fe2f1863f0cb6155437041e1811e174447982db120a202431186a70ee9039601088c0811f00840f080e5132228244b781ff011e0b3c432820b113907fe010899104d2311c50d830704e618e42f1893d053a07fa139cc471436155451184f517fa362c5f94269941205b404740a79322029c5f08a1b10d20c1c18f8bf082db196c2aa80210bc61b82072c8b103c207e4625816d01ca23ca0b6c26903c20084167816d070909a611481e084b7362c18f835f0b3108a60fc802108fe2fea0ffcbe317e621a418f41fb83f2008423f863a83f3195400441e1804217440be8991141225bc51386230eea1c842e6886483431124608417d82fa26fa0cfc239120105a61838168813b008423e809d0cb22fea0bec24f0cb9027604e82d9004211f45fd80a58cba15d460d409d804211f41718bea810f18440fc4021804202740f0844907fa02840d088a0804305f4134809d010e116401089ef127a25bc0528561047e185414e85ef08920ff42e884df0eca1b0c3ac825b095212ac59a8afd0332286c50f865b0c5a13ec264417d916205f404e822882fb027404380210ba227bc49e896f07fa17bc14e823f0a8e046630a86cf0585029632c84590ba227bc49e896f07fa11242f7829d0c2a08fc59a8616813b021c04e811905ba14540be85e30596029417c8ca903f611ec3d687ab11ce07f40a58157079623cc26d873d09d215020bec11905ba091c0438459004219640f0844904e61eb43d581fe824b11244734119813a09a4458812503c20274010817d0cb610c408c885f0c96281a0bec12503c202740be847b12ea0de443e81f1033e1e1c36785d4833f31641b688cc824b0274134808708b2078422480210cb217445fc82d5024a0a0c0cf85a2850713a43c1890109ea23f2092c5d1024a067e0cf8764824b02742d184e90f060ff42f585d1120a23f431185490ef62fd4380812505050aae3c38c8484e7120460841e191ce021e0438379013a328c0f0826985b622c20f0c08706f2307423d8c270296328c04e81e10ba222c40dc82b304d224ea0f0c08706f2307423d84050c02049c21e8c79142e309c04e85eb0ba231840b9819f0f0e1fb46428567050615441f48900833f198c3118904825720840dc8816810f067c12680870c0209cc67582dd190201040ef812b0a2e326c155805d03c2326c156851f11420c3c07d82af05c218bc1748b7e855f2e24208862b1709078616e88a103c20282139c19f010e15842f182cb049a180467582dd05f232a4020851503f60fc426683ca823317ac16d81b90fda1e2c3c3878f0d76324c3678667023224c41ff86a3102d04663678c93004215fc32d8561070e17442f18639059e09cc1ff846b029e0abc3fc822b03520464176427390a21aac4494229837222820f0c0fb171a2e0c3178b8a83730b6c2f58611053a08fc0dc857d0da207820fcc1b90b5a1d6c66081e18f12365a0dcc51d0785067e01080b9116205f604e85eb101223cc1ff814f0bea1e1c642851b0a3209cc15a409d8042241a043c5d1010e067c093809d049a33ac16e8c810d8e06e414d8517080e05f421d833711fd023e49e808f10c9067e043857f0042196404e82dd0902145411c8466813b008404e80b98ada22c204ec905010e0084219877518421fb44834087804218042e88087013a288c5038a21126e17ac14e84fd0c4626ac3be877b0eea1d143838c21024e182430584e9088a355c21d843d12260c842e38ca10ade0b640f084d6813b021c01086590c0215a409380b9049a33ac16e8c810082077c28b8c9902fa0fa42bb83770aca02720bec2dd02fa05e404180b4817300842e8819f06ee02e20cfc557004219640cf83e90aee32442cc8d2904520f242748321116215b40fc829d07ba0bb20fcc93d191a24d20cfc0210ba202e605c856d120a07e40cf823f120e17ac10e8bf5050715c446641f9920e17ac69588f2833f24c449e8499124d027630e85570a7e16642cf83f103d608d42f384bf065d021e4808021013a091c32c8421070e155c2b48481167e2d040938ba3033e14f4298837701720b7417c8c8104c60aa41538b99065a1a6c3788c170b06021a0cfc0210cb2120404e812717462d0459f85690aae091c300842111620b74640851505520a9c0cf8b99065a1a6c3788c170b06132c1db40b992c225bc05c849912a102e64b0896d1aa625ba04ec90104aa008432c86010842049c0fc85390a6a12045d185e104020a0c010865909021784100812717460dec1bb85350a6214e42ab8421070e2f9c1518c17022a1a5c34d8cd10de2021c1f68395016a2d8c5ba807301720272043c59f181a021c1d643dd920e117c48241f9824e095401086590c0210842408b3f16822e8c2f0820103f20a0e0cf8b99065a1a743588bfb04c22ed41cc8bb90506) (ReplayFast.packedGroup 6 0x9c15082a3024e31e46318c8117460bc40b980370a7630245ba869b060202ec65640699322262c4c7894d12f617ac2a482db0ab5018e0108487003200241c1836280370064004861b004217ec147801b02fa178c2b18975059e018c31c840b081a11bc4b88655048e082c22c85fb05c60afc6b08cd5053e0a541f78533067e140415382a906d601bc0bd80cb0a1606aa00dc0190012101400d806380a607e200dc2e3035d006600c801b00c61fe444183fb111d018e00d806900320b440048021010e018c35981fd118202a404b8459024a2d82043c06900320b4416b8009004218bc03186b303fa05b4460406380d2006405082d080370024034801905ae0b44202801b0c661b7c29b86b28037006403482d10012057c631401980d20024010824700320b2c24386b302be0b74296853d03fa318c0528477015219642da85bb0816103400d8cd501f6307c4b8802f0f6e2d743ee401b88b2121c0d0884480330954034800900420b540fd80870c6a18bc047845911ce112400c894d110a208404b8b61015602a42618063016e005c5d8810704be2e5a00cc44908b20024010880910fa0b6c0f8861b11821eac3d68553012e067c5b088cd015602a40de80670162006c00c801700fe0df419e40918c8a1ae2047c4050c02064c0938c79044e12c425987c1087a0d6c0ac815d011e008a043c1fb00d20b540048021045211640a684c3010e25340ff8884810f008426184590bd6174416d816111121fe444783fd08922ffc5af808702e205cc04880950486303c5cf8b73093604b434c416188b2008447384491012230404b8b5e829b1164004837f029a223c44584490936303a0a6c00906fe11642e8814d12b220844a883fd089231645d787890e0215e20a6c00906fe17ac01085d105b607c4404816107fa021c1218241029a154c0cf88cc829b11241fe82db0bd600843da87b912f615c462c849b0c8a1e243c387630e221b3c26f842d08561d04151811106460534336416183e226040b0899e83f701a416a8009004207ec2618239113a1fa44c887e710ca025c3f1819308b227bc2248b5f0c5e2d8211cc06905aa00242fd89bf05c60c6c31782290012144c48041ff92b2208404b81fe8453064c29a8c1c83f701a416a800903f6241a113c1930a6a309a0fdc9bf05c618bc65e41ad85d62f5a0b0c553033d03ee26681ac813b0274328408f80ba1182034c87d011e0024126806905b225da034c009011e09340108161015201a407d82dd08b22fa45aa8449012e211207dc459004226042248bf680d300240478069004209340b08405015203ec46080a1012e2d6c51f862b0dbd03ee010808f001209340b080a91182193c0504069811e002407d865900d211640928bf883c3121c61a40fb82be358a047c8b110fa03ec0dc82db011e18fc00481e10cb62c1c62381fb032611645fc844913d609a44f341938c361014300819283f724dc134893283c303ec16d81f1011e15540f080e50aa6067c22c80090c36008446688e7101215dc224809715fe07ea105c031005e09f20f0c08f01f606e4004861b080a18040938c79087a0d6c2308361032622820cfc57106de20fa0c9c5e30d21023e07d863f0cb200840474069880a18040938c79087a285c1ad846100d233ba07dc0fb033e064c0f041fb88a22d5a0c9c2d90bf60c6c01082371182240415f8239119a0fbc0c9419f81f6241c2fd82e3033d07e62f18d86833f0c6c0cf831b046e2efa0fbc5f90ca503ee07d82d9014a07862b6896e814b02944df41af814a140a07dc9070bf60b8c5f6809d8cba15d4329408f890e2fea004c08f001207dc143809c80130024047802108fe03940d784c301f602820d7c0e50042023c23f80090142321c0fe816d815203ee450887d053a03ec04b8b5319362d32053cd010c8d002604e80090c7e023c01082cb0bc607ea04ec0090c7e023c01085d108fa196407288f307fe0dc404e816d0592029c27f416d81ca002431f8659004211f4047816d1136218c04b8b630152130c0fe8c8682db023c07288f306e20ffc004863f0cb2008423e85d1014f153c6978cdd0efa1dd4390850d02962cf430882dd190e300c0f786410a45002648380a7011e002416681f9004211fc0478495046e13644804009814e023c10581f702da07842e8824d05be0b1c0a580090a1a32543bf8623035e13fa004c0a7011e05b40f082ad081e11d40048575044d082e053816d05ae078604782c903c223ca0ffc44916bd078601085d108ba052c2868c950efe0bcc48240a783c207fc04e802108fe24f414e8021014d07fe114809c83c3027401085e303c207ee23f863b195e18f20f0c09d0bc607ea0b6c16d004226440ff8925053a07840fc847f09ba20920f0c0210ba2263c31187750e42261c0f0808e83ff00844c3808f0ba20b241658889131e33fc3ba872103c317ec26a873312f505b60108991011e05b416c81e103f214920f0c021132211f45fd81af849e00220b6c0211322023c0b681f9051505b623e82df17d5023e04788b08257157c0d7408f811e17ac16d81b903c2082c0b6893107fe096c095416d82da023c0f0820b05b617ac16781ff11261fe41ff825b829e184c2fa851b055507fe16d81f111e6184c404416d811e078410581b905b607fc0b68c4704b618e42f188a084b7)) (q (ReplayFast.packedGroup 6 0x2c605888e481df0b7405840a5849e053400cc2711962093c2f185af014a0b6c6ae878901de058c477844900320be41784163996217ac05282db1aba1e24383878719261c043c586f904e2029c12784a90bc6172c2db85b50b5e049c31882f90c0e182c27484f709f20a6c1518d57052e058c02081c10f621ebc17888d309c60c8419a81ef11f60ffc27283730482090c1dd846d077a02f40a9818a83df0de46218c268317062c013802b0835062e335865f05fe105a077c5e3122e32c405282db1aba1e2438382710bd6093c2f185cb0b6a13b430385a30c6223ba052c271196217ac2f180a51aba1e24383831105ba03bc47780b18b9616dc2da8280814b178c45b85af0b6e0b6466a82711962029c2f585e50bc614543d780a50f121e1c0778c9311de3204058826511f60c5c65440a58bd60294321891b012e058a0bdc379184e05740ac85570bca178c2da85b30b6216bc15b83e901f215dc2a88097088635cc01e82de814f0a4c658824f0bc616d4053818b02be1764125817b0f7a1eec2d4417b8bd6058c321878b0c2212a446986b303de05ea125c15f058a1e8c3d285a883170a4c2f188e10526178c46185e3014e121465882dd0616145414985eb049e16bc2a58307031609ac224824b05f2283c50985730e0509ae2a589e3112221343b9837118ea32ca0c5c1270bca0b041818c06814f0a4c658824f0bca178c2da818b0566029c4a7896504d6092c222875512b9029e2f182931962062c15982db118617ac05388fa8317062c18f42b3852609c20c5c2930bc623842da85e3055632c4004831b030e32c42e585eb05b6191c3c487070c160a8c1278c3f09f213b427b84e905f21e3433282930bc60954253818b11861e24380878b0dee33642a5830701da0acc17989ae863f0a4c188c5e3116d0a4e1278ce506220c7c1278cb105c217ac2f185b50eea308432182ab05250c7e65885eb0b6e16d42d7815f0bb20a9c3bd8775184232ec32186470ace15c416c88d1118e2d2c00c88c886230c8c188831f196217ac2e585b705ba30a469384690806052c654826519022352191c8d7062332c42f58d2b117e32c42f58d2b0b96093c1888549193a351c3be877b0eea0b6466c8c2103ee190c274857101de23d44728d5711950c7e1278cb105c215242f585cb063e34ac45742e18bd60b8218fc5eb1a8e0b6c455431b889a0022188c14d19750c2e65d80630f110a4e2b888a880c71c1c3a18cb1049e16dc2d7806305260e7a077ccb108920ff407742e199ca1dd461082e0860315ac46f42f98bd602941f0817085e70a1c179866b19961a2c18385d3083e100407e42f38fae355c3e242f18ae6246a176c2ed0ae615ec4d942ed922615dc4d742e78bd6113426942e185b6191a16fc33119850b2e16d82ca859b111c6b642cb8c92191c28d89c2859317641558173171d0ace1fe82b285870ffc34942c18b6a16bc22142b78bb205bc5c782aa8567111c20b42af85b611ca155c48718650a9e672824e85170f6431487311875064e0c981f684e70ffc245854c849f093c2f2890c849f093c2f288da849f09cc69d85cb051617ac004844d0ef61c1c30587751842093c2f285b5054e124c24888cf023e23a2153c5eb05ce191a010c5cb0b6a0082150c3a7090d0a2e1278d770515047e6ab8b87023e05b214ac37908f10a3e2868c7119390a2e2f28910850f009c015841e849f093c0044281990234d43aa424f84e617941278909122217b42b7828106210a0e22c8c0085030b6c6428c6f1a75093e2f28909089a09cc2f285cb0502093c48542818bda150c2788c38803f16bc00f40ef8b9616bc3888707085a03bc30542738bca178c48742718bc62382135c96512ae25cc1e0894e84d30d6c19e425b88c210da126c1c710c108e610c811a8453155c32c859a83030d1c0c0422787d215dc63d420b93e6094204ac4ad012907fe1a7830a83fb186c2ac41fb8bb612f20fcc557056d07de2ed8bac835f00ec01b842e835706ac67240ed860e03b20d5c4ed035503b61ea80ec8357344461f41a181b21a820b6c5fd02d9064e39d862082f715c406541718b9e27920b6c3370885058e2b888d282c308745fa414d98de3392092c627056104762e8858681f707a462f40e586f211ec60e40cb86de14aa05cc5d11a0902c60af82c11695021e09386010b6a16dc04340a58bd61d2204bc3e9099d02562578501168d021e00d8c8080d307dc2988c1c80c713b419c40219aae34845c3401b887a285c22140198bde11241fe87110e0e10ac69285a28013006400d85d70011006e458801b0ba2018c03488e709be1dbc36485e91011006e4588021003622840dc89068043002400d8021010e180420282d9088206bc0fb89d3063622844608901024e14c41f788cd053a10f460e83d70c06023e3178bde810f006c2e8880900d217a43608c4102c60aca034c01b1141018e00d811c803f0b8c04e401b803200242eb801b0172018c0728019059e178c04383070042002403480530326116430d8125048e2fa45f7831d063e25c400f806b05021f82043c06300320b3c01088fd00d3091c1b18d030aba007c154810680c7006400485d700361964010848700c611640928c1080c700842438009186a1804202806300361964123861b0ba201a45fd8b3f0b9209c41328b9917ce) (q (ReplayFast.packedGroup 6 0x155c01085e50a7a01fc1d18c19037e162a03fc53d0a66178c32c80870aae04cc010807f074e029c042859506122d945bb816b00f202fc63440a78bc6196414d8229014b029422c81ac814b17942db85b50b5e049c14b86ff088501fe299855700fe028c10340878b6616c407c81f9192201fc05140119962002400885e3030e21da00cc24f0a9200840088cb10b9616d40c98019132a27242f6877b0e0e168c30386311309018e031801111e2004448e81270b6a32c4318824f010e1524010801104aa172c2d780a50efa1dec3ba8cd90e3a1c1c62083330976181c04b860d00560c142d3829b18c20b640e888b90f660a8c158851b03e61614356822d0cd502961538086812f172c2db85b50b5e18c409382dd1aa21832031c5e31962004401085a30eca198c1538920804332c412784f5002202940438097132e13b451689d709d200845008d5700c626d2052c0a5010e025c2e5824f19620044058801904aa02842a4860f09f213dc27484a907fe0c1c64e8021051e1df43bd877502d2336437b87010e4207ec10b80f11abe0b0c20b86830ee6037c0618075026a029c07e87d90d1e355c33d87c701320ed410180ca816313e427684f704aa26543f887ef13aa029e18383ff0a923274147877d0ef605a466c86f70e02085c0788d5f0586105c06f80c3026a33e2052c097049e021c2a48cb109da00442f180a5132a28444ea8a1f063618a40a6877d13fa1bdc07681e1136102962f18659012e17942d7857309d2138c181824f0bc6121c60484b7176a09bc5fd4097849e32c427a8011123a13a404b824f010e152465880110bc6172c32c8227014e0024052818710b1029e4e6818710810296004818704e620da050c01111c5025e1278cb109da004404b8a1f030e21c204bccb1049e13d400885af09d2025c271857310ea32c4008824f09ea061c5114097812e0044658824f09ea247204bc5e506060de427485b10b5e155c2b9872f09c2025c2ce83a7065e084414840978b5e13a439783790b62155c270819707d6025c050805d04b5028619a804303dd025e2f184e90ae616bc39783790b62155c270845907da004465882290cb20a4410788e306362fe2044c0cd0521021e2f180111241018e1278549196233943be86f701da002200cc0111aee2312008ccb1014a004400c84930011006600c85e30b6a02c405080970172057c043898312fa253c08f82db00c6264a043c01902be02c431f85e30cb2021c04482db116d022665880a50b6a0c6c12785e3014e02244ff806301dd022665880a5003216d418d85e302f60b2414140879962029400c85b5063605740ac815f0162093c2f185b70b6616bc3e1895313420b6c03180a701de0bb44d7843718f2049c04381fd142e12d414b81f5011102e62ec847906f225f204bc0190b6a02e4156815f08f20de404b40b9849e33943bd8707049e32c405280b10bd602e40048c3f035619fa05cc24f003216d416d84730296176423c8379117502860588cb1014a17ac12782550b96152c18380f7193a1df43bd877519b21bdc3808c21188202e40fb84e9023a321428d8519071a0e4406180a10cfa0ad409285ab082e1074226825e8143093c2a58019014a16d40af80a10bb20b146598878823b02941278cb101ee32743be8cd903ee13a405c80b1003216dc16c82db023a19f45a588c8823b00642da85d902be19f207bc3870032178c2da82ab01ed03be4ff89b3023e28aa053c5eb0239025e45d85b50bb2057c45340639962093c27685eb0b9616d42d780a6804311240a640198042025c12785491962006403185cb0b6a18c42d7812708860c84077814f0bd60b6c5fa85711195053e2da812702da23d20a6c307193a34641e7411d882a05c200cc019016332c405280110922002200cccb1012e0084052824f05b6239400c8ce50a321dd439081b1029e201204bc0110bc6025c24b88ef012e02c4008849901ef178c46940ef8bd60532058ccb1024e0b0419085b50c62093c2f185cb02da17ac5ca891709da162204bc5e311f500862f1802111f6018e052801119621234004402180c60084658824f014a33943bd87070022125c24c85cb031615242f585e505ba03bc28a8805119223ac0b4809711790086658824f19ca1dec3838011092e12642f585cb0b6a22a44568021116613b4318860680c722bc2e5824f196202942a480110bd6184425482550b5e0b7428a86230efa1dec35d87010e221c1c03180b10892126c1fe81af0b46137c3ad84f709f20a6c1518c61021e10bc403811d050e105c07b82ff096e0ca437686eb048a19840c8816310f5062e2a484f519ca15ac2f5877d0ef61dd438e87071842161430482e50fd905362768d15065502960a680a5049e09c42a48cb1002217ac2e58ce50ef61c1c46b849711aa008446e861f05b2018a0a6c0a5049e09c42da85d90296057c15788aa814b0294463824f04e2152465885eb0b9615c45fa82d905b622ac3d387a90625029600880a5118d029e6468ca106421e2421c87071a3d029624c88d6803317ac0a68c84802332c42f5824f0bca172c05380190a92029400882e119ca1d9c3ba85711842191c16c88ab118e145404b4011814a093c00c8cb1060215240084163841a030410440a59962006412785490bd6172c0528647001218a43bd870705cd) (ReplayFast.packedGroup 6 0x368c00c8a9f01b6013c5738133002a03f434786af01ea083455984af09662c642cb8b6f046e2b141008398809b01d40608098802b006454f804f15ce01cc09980f5004e16e42e185c50b7e12b425784b3096216cc12c8ab315ee00c410681b51aaa00540db827f04362b6c0368b1704022b1452080c10072255433c866f12f208445868d9b19e900660278ae7026603d400c80c5017e02ec56d8a4114b608340168239007a03dc2e08b15151208b40d04019809e2b9c0998027095e12cc1758b1915ee2b6c2cb812504722dbc5598a41158a09640c782370402013400c4073895a12bc0e281d903aa2c5c56d859506ce1412027c1bb19a202bc0418adb01fe03140398131015a1ab434582e916122bdc15c80cd009e314c100805315660b4c12a8739001603f2066c0ad01062b6c57b82e916120ae406280ff026206ec3458cd10a6e149c52080cd013220a4003825503f60884168407381a6033c5208a5b019a01cc04c4083810603fe05680af02d629040808b12810702b40418a4101df08e457b4083815e06ec66880bf0106296c03980ef0131020e05f80ff015a06ec345803d010604c441480fd0402035c66d8c8881ff02fc12a886d156602bc0d68b1703a606ec66881850132001c58a8cb5042e06ec34580270252051c09f80ff162206fc54484a1045a113c0064185815e03be10080ee815b2a7c0568a41015e06ec66883570402033456d80ef83d2035411e8597163102b654f80db042e02bc0dd868b13e204c407e825510da2acc07780ad039e074c56d81ad162d03be05784af09620d0402480ef162e08441a48245161a1a6c19d8687075e0f146b28a5a815b02bc0698af7015a064456d40ad82622a7c01380c50cde1a140c280ad14b506160138131018a19bc35489f1005a02bc07a85c30b8a12cc258803d00f6008c079813f162a06342508b1106ca1182057c02703be2b1401c80bd015e2b6c0e4813105d22c245878227030a19bc34285350a4e08bc10080cd16322bdc520830d14b602b454f84c305720e8c31782d4819b12b42598201040a0c5455940af819a296c1148a4100e606ec0ef8ac5017a00e40c28b0f19a2009c09881f902d62acc03c81c70cde1aa434280af07aa0632114c1e901a22bdc10c8234819b08a429a8527074e0334029848716250336066851e817b2c3c06480bd01862b6c52d8a41045307f457b41df83be32620c2c341030906ee34b82290375091654484af09620d040c280ef162e0d24586833d08420cb20fac3410b7217142df84af0b662c441a38da503e9061625684af142a0612113c4ad095e15fc2c08501162d06ee56286b50b7214bc25684b3044e0a143298b19048a2c5c0e681bb031e2acc0f281b300a61962122cb150b7214bc58c85350b8612b42578c4f142a2c3c1ae8369161a0f2421c8b1108460ec446442278d2e089a116c421095e12c42128429162209a458642298512089e29d8a88843b00e40e6866a842f00e401b8ac505122a2210ac4ed162d08461a081bf0692083e0b08b0c841b17142d9812504f2143a104c4ad095e052458c42078682064c0c24203843208da0fec07b014507ee68d886d14ea09540b5813101f907e60928af683ef01cc25784b107662bd458783af0772039c58641f587c62c320f9c0bb018a29520f7c4ed09d624620f6c02f096612c404180e3004507ae0f5835506a62c920f5cc231665078625684b119c106fe1a78355162106c631782d6835f098c64d415b968e2c6425b8abe82af055c0ad8c88835b12b42578367133106ae1b4819283331e7c0ae41978a5e149c2cd859f15c603be0f680ee832707ac04b411d895a12cc08e41918432147a0c5ca3f15ee0e2c57d417b82922c1a0b8cd43150505b61b4809682d3077464c406580ce019404b416387360c620b0c4af096210d419e415f95fe1814572415d895e12cc5b7888082b3096455c40b381660f320a7cb1b161a0e2c521414d92922cea0a5cabf15e609645414135895a12c41334125895a12cc10a811d83c606ca07cc3a9063903de074876881e30d941fb40ef86ce025a076c8d901bf002448140cb949e05ac541405580b2015422d40b98aee0e5a058c03f0086110a047c08f17c9029e1ac833c814b186c35e847881430e0405983d0812f12bc2568506810f32543c6872919820b2a042c1e7036501fe03e802280c7186c2fb40218b5616942d082db043a058412b8620803f268c4d3401980720932008c5e3003e02840108cb1049e17942f185cb0b6616c4031831b00221524314877d0ef63364380870703ee11c425c82870c0e18340cc81d105f60c142d2829b083203d413a80190aae01fc0428087037e16340fe853f06f6120405183a4810f018c658831b0022093c2a4862900421df466c81f70b961dec38082870e0e183423881d109720bec18286070b4a10640cc829b01ea09d400c807f0aae178c32c85b30b623064043853f07261662043c0210bc61964658831b0022305422c808500c6172c12785490c521dec38386070efa336423881990c1a0a6c38085a5083203d413a80190aae12e417d85310b1e0e9c10c809705a90216658831b0b960044010824f0a9218a43bd87070c1a178c32c808505d62f72042ccb10636004412785490c5200842e5877b0e0e183414d85e30cb2029203fc5e30cb2)))) (q (q (ReplayFast.packedGroup 6 0x2c8c01d80c30ee21bf4628820107ce15fc11e4089800605ac0b38a8101122aa203ac00300ea02cc0b5816714e2022454d40b3800600340f0807515d602f405f8025022a07ac0598ae9007625e437e84ad09621e5c18e806700da0e1c3b883e7040208ac2bf823d15a101d605e80bf004a045400184ad096203840778a7b0f2e0c74181806b070e2c744958979154a19e40b3807481f329e44958aa281c302f408a8003001a07840f580b301c203be302890281c32c740ec816b017e0094001803b12f219e4012866b0d1612b425984b10f2e0c74036838701361dc4003820101fa06cc0ac40bd800600340f08b20815f02cc001400d800618dc0064075813601e403a8a61009e2a92056cd1b03122ad421382891509020e51b8d1b1479003600184ad0962149c006853501f1005e0ec81d315d6346c55b400d800602b400680c7164d00360708b3b010612b400185c3002e0c0c08280ad01c207ac6b485b9165e29f458f8027007602bc553804d087e02f400640af895a000c00b8303163e00ec53e8027165e02b45938083020a35a40578a1912f205540e68aef05122b32006c4ad095e21240068846815f2a4405e83c68107000c00b84ad06060384056808301472a9c0b28a7c8107170c2dc804d087e04bc041400d89de13b400640839ad22c9c2978527160208e42ce814d13d5005e057810d002e098c58040178266038400180ad0a5e17142568527096616cc041859d0686005c13b4083800602b40708b2716762c0410180ee802f028c00b808282670434057c0af000504c606280bf147500e601d8039158d04be05e8b1e822b04e409b8aec820f071464c81888203031c2c940ff938e13b44e240f595522cac54a850916661f7c59140ef9b42053448c40eb8b2e1972074c62f0cb9032625781a7019207bc27a894481c304d400140dd870e0c72066c173053103262578677034d00be0178902818312b425780c081870d1c09d40c18b2a325a05ecb2f084e2a42059c4ad060502be0358796815b12b4258835f02c5029e59c8b1f08522a4204cc99d1349024e5498093084610945454093963a10a4547404d807e03a4026408981c6020e3cb806b020d01fe2588003095a0c72039c22105ad00c61ce8486805f12b4257819a802b16442804005873a06f2001cb13000a000c53a801500330d944334015802a2c542508b10802b2c540028015162200bc0018a750b72170c2e285b30032118c05281011482013c0188a5a809f00f40f6402f8842108c0178b0c80632c5425784b1006203ac4cf833f07722c32018cb15075e07dc395849c805f12bc25880a6803300545888005162a000c53a85b90b8612b4259879f090200bc54481f5087a014c5208037045a04bc00587cd108a279c447871b012632b40e2819d03662aca00ac005000629d42dc85c30b8a16cc54380a5000629d40178a41028a0d9422d8421150e2a7c00a80bf078e0062017c39d08fd00560b3847f073a2902002cb15000629d42dc85c30b8a16cc587804f018e001454f80a5005e2a24096822d00620f1c34f81670db2290457b80151622250c24081af002e014c317825115c500be001879f14e900160278b0f162a000c53a802f01c62a1c5888139000a005438a86810d2a01cc01f80f71912296c03883b280e72c4409c81151511013e58784a3162900c606e822d022500663cf8a88802b2c3c58a800314ea0d44005822d000a0384544400b88a60c6c22b4005962a000c53a802f0a5e14d425784b1084208b42118a89161a00fc19f80b31911000e0278ae71b460014001800b02d62902005c005000603bc4f84005809e2b9c07a81d503a22b6c1068ab280070054587804f15ce04cc0018a8901b2002c520801901fa0014064815d15b500660278ae7095a12cc12a825915662bdc10d81b68017000c54480d9002a2c3c0278ae7026612b4061800501fa095412c8c2f1565001606c8037161e013c5738133004e12bc25886890d1e1a546568341068a2c34262833c80070054587804f15ce04cc07a80270b8a12bc2d9803f0032000c365868f018e001452d80350cd61ab40188ab304f609641df80fd153e035c00581a3034a0134520820515b6206c15282090429013625984b1005a01fa018c015161e031c0138019009e2b9c099800514b600d43358cd100061a3c01f80f50a5e12b429384b3096200c41068adb009a095407e80d7000e036c0118a9f00fa290404c8201010a2c5c2ce8581101d013602780f5041a2b6c01a8ae70266009c25684b31aaa06dc58b82011651001600a8b0f018e000c3478019007e013c5738133004e12b4259807315b60014559803101ee2a7c06d80fd04aa09fc6aa81b715ee2b1458b8201043608745208cd100990016001868f00e62b6c00a8b0f018e006401f804f15ce04cc0138259077e03f454f8005001603dc335802d0d5a290410281a280e7013c57380f5041a2acc1df816f153d000e00a80bd002a2c3c00c804f15ce04cc0138cad00722b14001806d1931000e0138015161e00640278ae7026632b401a8a5b00762c34001867b0de212bc258833b02c20ebc5888b15093e0f941ef838700e602645618a4080e700d452d8039158a0804115808915b500661a08351068a083c5884015809e03d42e285b3002a09ec1068adb05d62b9a00ac04f15ce) (q (ReplayFast.packedGroup 6 0x2a0c0b2816b155608e452740cd895a12bc280865b168e061c01740c78812094c07940b5920600243e487cb018d019e14680b5074e019c17a40b584ba02d41d340c786a219c2062c18701d9030e1e984a6810315dc1868b8f010100de255803680b7170c2dc85c500b60292041c00105f6020a060c5c5023a00f205fc5bd00ee0b3205ec23f023102a61f683eb00890256017809481030c3405481bd01020f3205dc1471969021e16a82310466011201bc6110be2344c65d402180420b6c2468063010e1e1c2328663006d02d61bd80b4809300fc0918175009102de481800912fd017e2a2805e8167033c07840898a6a14bc1e640338c3a0aec01985c880ff01fc0448837091a20ba044c48b0926216203fc86510621264428407980f22194044884e80f301e4044807e815f092416a40ad994e0b52053c5270a6a0e8a050c7ff07b6202204fc5270a6e089204dc2bf05ed026605f80c701762d22048c1e303d200e203ac20500e9023625985270b8a05dc01c40898922122442c40838a4e14d41d3406b87fe01aa03fc48d108501ee0968139085901e6422849710a101d625b887e803f268c04c801f141101be11f82b080bf15ac0f8822b05b6191402f883f0e9a0e22036c405023d01ae030848d1a45018e24680610c8e192464a8d5880c312343c68d5d1949017e0f8856b045602440d440518bfe15ec2738c9f066e049c0e080a100a2110a019c03302ad017601981da80b700cc3f14051806633c2025c03319e90126019808c808f00cc64440238066008a022c03300dd010615c82d2800705940014011802209da01ec01104f900ee00882788073004413d400b8e32002a001c0bb000500de28886248067016c030805f00ba1e4c0c387aa805b00dc67d40298a86123c14540278c0200441238062804b037c41d401d890e0a54240401580020bec0b8400d802a02fc51f8015017e003405d8a3302d228e43ce8017149a007452184d10002049451b84b7095a19d200ac00d018e005408081fd15f50056259800d095e2dbc05d8015004a009c52e8001001a005c53284b3095a0d0c52884b7016e294c268802903d2299c2cb823a8053298453284ad095e295c3028a28804b02ec00a802714ba0004006801714ca12cc256834314a212dc01680b7095e0d94019802914a613443f5802480670d940198001017600540138a5d05de003400b8a65096612b41a18a51005a02dc01f814100de077452984d100721ba40ff838716f100e60c780470d6d00ce00a80270a5e14d41e8402980820092013c00d017600541ac8a6313ba165c533402583b6057200ec3c50039005600a85b9009a00342e281690199007625784b101cd005603d8015004a05d400e402583062a4200ec07b007a00b4644812102f1005e1b380c0802b01ec01e802d1912035c0c180b7016a043c022804900020ebc1e280a7163e044c177869b0dde0c9a006c0c5018e07cc0988add00f6060c56f4007895a12bc00a400381b60fca000c003184a000c25684b104ce12bc2598001038a001c59981cd03862b2a003c003001a12b425889bb000200740e6800700ea000c00681e1004a2b242528016804b00040e28c98802f012c02381c5095a12cc5368a39031205ac43681b304aa080400b401d800201d4083886d04c22c1200bc8290039001e0008075000600340f084ad096226ec68d8143060606244958289000e005c6868a4d011203d200bcd1b03120a2402381d3002e28dc0568a85152e12940b383c6800f2ccc0e98ab8800301d4001800d03c207ac25684b100022c9400389bb0286291c4958aa504261e7c5474007800202bc58e8007000600340f08b25018e2ccc25684b1020a29ec01389790d520c741d08033148d001e00184ad060601d414d80b3004a00045238003001a078459280c703d600e403f83870f2e001c552821300522a3c33c866f0f3e0412003c003001a07840f580010166291c03a829b004a00e403f83871a3a2c94063806b12560414585866b02d63344345809b013e001c10080fd04aa06c46094001817a000c25684b101ba000c00681e10186003400181e103d601d401d80af000200e409c829b0106038401280790cd6014466886f3005201b453b84f3154101b60f080ef02861e5c07c892b00ce01b41f3857f0b0208ec54c40ef94f20ec453f4079807204e414d802500a21bcc03c40e1905a000a041c00d000607840f58075015e00e409c84ad0962009c028866f0de61aa401989bb00f3000c0f08a45148629ac525403382d60632000c03902720a6c00181e1006612b42588797063a016403583a10f3a0094335805119a21bcc1ef8b1b148a00a407c8aa302d6026c03c800114be109c07b8a8c8053059c5a14025804e00a40128083146900e601c82891b4d030e05b81010f3a01ec260403b800612b41818003001a078459580c71a1a04e40f58b23007602cc5268025011227e2059c003105a003203ac003001a12b425880b300ea030c4dd8a4c8187000c00680b300ea078425684b1063a0e845238a45147a18142528902816714dc2568527095e12cc0e280b303ae07640e981cd15a22abc56081b3024a0af2059caf103aa07445708abd0332083203ac0bd022a000c00681e103d601d45998b2b01122bc405f8025000612b42588797063a0c0c033806d070e) (ReplayFast.packedGroup 6 0x3640ec802c800f000c25784ad000e025c59784a11671001e00380031675001e001800105f600240538007167d00260048007002100260018d69016e036c25784ad000212c45978b27001a04e41c58a4900160024352835d0dfe10840c98a15159a037c05a400b80ca028a004c003120600245978139001a16e42e18015136e10fc02c800a802b240c00480031396000425689c505fa2cbc09c8b1f03020e2c52485cf025e013465c8cc71381004659f80038006001602b8043007e16e42e184ad095e02c402a80930faa1f3c3e887d309da1e82001c017000a000c2e2801500a6047400c808b00210066002801500a6047400b80030b8a0044002801500a6000c0a1801b0416020c23f4015803200140758019002e0054018800500062c84481801d02be2c1200ec00105f6081c2dc852f03d219643298285003a147c6ba80d101ed007668d8089013d00665838017800a000c07780150062005c00e862f0031007607580199b3e01f44814017800a000c0778015006214bc59089031b3e18bc32c80ad000a000c0778015096612bc0188b211206367c3178b6f01ce002409285350b8612c410c848108f2038c027815d004602640438071084200d200ac031000a16e429785350b8612b425785b30292005c0c9864d06ba10e41e4805b003d001600a80190c5e014c0178005003a009200cc01d003100be018801d0a5e149c2ce8b21005e2c14293852f003a16740188b21005e36b400a4031800616e42e1845910ce0d6c3cf8442803b000c08080150a4e16cc00e8639000e033200ec015095e12b4280862f032d006e00185350b8603ea00ac015003a006c012c00301ea14dc293822300e90076001801b0032005425680730cb200741368108803b14bc00a85270a6e08840564019800614bc293859b011a00645a28b47166e1284017401b802a03f400380e0802b000c2e18b6b0039000e01d8003006200546a0801b00a60474060886b00a6030425684af011602ec59080971609006e01d8003002a2c1c07580e0802b00ec09285c5002a00e4012800305ae18bc29785b90c9a170c2d982d1019e2d1401985b90b8614dc2e285b3014a0b1c03f8079172201240638046802b00ec0f48025000600c42dc852f0a4e00f4317864d015e033c2cc805d002a006c15480a8803716cc02d847e802b16e42e185c50b7e12bc2d986bf10d2006c00a83e3012620e201ec0310b72170c2d9804b00660b52018c00105f616e429785350b8612bc0d5801703262c84041835d120600244e380b708720f240a789b7064a266a012c03b024a1714012803900a6000c00082fb095a00c401e80eb019e056c0a58818807b014c2dc852f0a6a170c2938083010a1664241865908f2010404e40258076014c01e80eb00ba033c012807d968a128459b403d80a6000c0794031802e0382001c03b095a12cc1a1807d0102171401e84af0062046c002830d104e000c2e08819103620742768b04800707a46398002806300ec03e80810a5e149c0298031010a02542cc40858cba0232040c4ad095e05ea03ec03b01a212b425983430a5e17142938219000a01f404085990c5e0b5c28f8038810300ec10c800500fa03a407c407d8356033201dc5370a4e0204065803b0446037403a403b8102032c01d80dd00a602442978527010900ee040807d0b8a032c01d85c10a6e149c10f852f000a16740648b0480fb032c04080910a5e149c03e80dd00a60216018810280fb032c040852f0a6e1714293821f007a00142ce807d104e35aa03ec07d015502060658091000e0204041808501e102060488007095a12bc04081e70a0e0da4066cb2101d902060658065095e12b428085b90b8614dc2e285270b66087c5568081014a209c240838f00fe2c0a065c0910c5e02560be8658812303f40488031012902be0668966812b032c07f40918a5e149c2cf808d812a2d142518b2c8117149c2d98053011618e202ec0d506ca0172025c00105f614dc2e282d7015e0244025808c8207167432e410186d2219a06ec5c5095a12cc06e81b681ff14bc293859b12cd000e609800280eb01d456a408580a6021449640fd895e12b40cb850081f724ac23c40f9819e259a042c5c5095a12cc042803d02fd012e0f485b90b8617142df85b3050a35d402540dd81ba00ea001c00115fe29cc54e8a590826000a07bc00105f62bec51f818b14b2040c581408981a212b425984af0292170c2dc843d00020bec29b85c5096207a407d836b18fa0cfc3b080890532065456140f59a3624b2055c53710da145c3ae4087895e12b40a4804f011204f400082fb0b7214bc2e184b10b66358419f80330cae0dac0434035822a036c07a80ab000212b401a8a6114ae1bd452840ab81b6000401586610ce21a0405540f5800200ac5998a65006a19c2079c08301e316cc02d848481df07a46b8407384c601ca073c0e703b2073456040e795e2072c56740e180020bec29a852705410046008810b02b9037e0e581c915a1022e0f48597011501d600084ad147e2ac403a8b0480e714dc293886d00e5007e00f8b4481bb000417d8527096607940bb40db80020d2c1a68b2481af2ce42518b26806300c4029800481572cc459283b314c1028e02980aa812f240c00480fe80b30164026879f014501663cf8c8a80af016402b8096819f))) (q (ReplayFast.packedGroup 4 0xc3c001881505b600144048003102a01ac4014005800a00241878003102a0b6c4048061192a002c1ff880280172014187812702a605440018815101212346be87950f22200c36d846510020dd40288ba5101a045c01b86970482197a002c30f0006205416d880900c21c4c385848d1afa100c2f986470f0e02f4002880280130c3c001881505b6202403087130e1632540108813091a35f40048801100601ac1ff815102a6018c23287870a420dd4367806f001620142f980048017000c40a830f1afa1e543c88421024e014440680370482003c34d8117174218bc5ce400980062054404830f05b6018464a80088007131c4df800b1026204432a880f1012000c40383f51005002e0018807101235f431187750e420afc40080098db6200a001c8090006204c40182e3057e14a46b0829f100215d44078029100a10dc03486cd18f2121c04d80b300cd000e4df86550006201400080e5001220443fd829d101e02843018a6907f2023a004c003086e2012001c9bf0caa108440882e3057e0a7c001880c800f200c3fd830f03722042002c489017d000e40788051002004c4014001804e0014006800708b229a469e8421000201141b284af095a000c69e816d1676035c04b40018002000c0b68b3b069e00ac0948145028e050453e8aef1522) (q (ReplayFast.packedGroup 3 0xb6c4048c2118823284165880d0922124c402806d100100060028807061e000c40a82db101235f43ca8791000e095400088050be6124432387890f0e1c0438886cf00121ffc23d83790ac225d46bf82b10b560904121807b100616f4622844700ee044420d869b05f60bbc1d183ab001e034c0388c4c8013000c40a8809000a201c0038001100a17cc18782db0922191c3c48701048e35f400482cf10060ff467e812b101500260018815101200144038007000220142f9830f05b61244323878d0cca1e1c36787890e221fcc6bf805f0aa60ac4407819f0b562004408844b08560c8406180b8800f000c0038814800b) (ReplayFast.packedGroup 0 0x314000881300061dd44d64003861e00144038003102a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22354 : (runProg 6 (evenMask 217) (s22354,get4 s22354 0) p22354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22354 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4773 u23 23) u78 78) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5813,Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z7790 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z5072 u23 23) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1368 91),Z6162,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3382⟩,⟨⟨Z464,(R (R (R Z5294 u23 23) u87 87) u112 112),Z464,Z464⟩,⟨Z1723,(R (R Z6554 u30 30) u46 46),Z1723,Z1723⟩,(R Z2713 u124 124),Z3696⟩,⟨⟨(R u16 Z771 16),(R Z5673 u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u117 Z1913 117),(R Z7124 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2878,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4819 u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5848 u112 112),Z1125,Z1125⟩,Z2189,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z264,(R (R (R Z5201 u23 23) u87 87) u112 112),Z264,Z264⟩,⟨(R u32 Z1412 32),Z6266,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u16 Z2461 16),Z3445⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5312 u23 23) u87 87),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1765,(R Z6642 u111 111),Z1765,Z1765⟩,(R u53 Z2735 53),Z3735⟩,⟨⟨Z882,Z5723,Z882,Z882⟩,⟨Z1968,(R (R Z7287 u46 46) u111 111),Z1968,Z1968⟩,(R u57 Z2917 57),(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4867 u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1253 57),Z5998,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2240 u111 111),Z3231⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5251 u23 23) u87 87) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1496,Z6406,Z1496,Z1496⟩,Z2601,Z3563⟩,⟨⟨(R u68 Z581 68),Z5404,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1818,(R (R Z6700 u46 46) u64 64),Z1818,Z1818⟩,(R u53 Z2754 53),Z3784⟩,⟨⟨(R u91 Z958 91),(R (R Z5761 u106 106) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2007,(R Z7644 u30 30),Z2007,Z2007⟩,(R u121 Z2940 121),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1325,Z6082,Z1325,Z1325⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3323⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u79 Z1595 79),Z6486,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2658,Z3620⟩,⟨⟨Z645,(R Z5559 u112 112),Z645,Z645⟩,⟨(R u68 Z1859 68),(R Z6877 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2787 117),Z3854⟩,⟨⟨(R u68 Z1006 68),(R Z5793 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2053,(R (R Z7693 u30 30) u46 46),Z2053,Z2053⟩,(R u121 Z2977 121),(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4777 u23 23) u78 78) u87 87) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R Z5822 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2125 121),(R (R Z7814 u46 46) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z5131 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1375 91),Z6202,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2402,Z3412⟩,⟨⟨(R Z490 u106 106),(R (R Z5298 u23 23) u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1734,Z6570,Z1734,Z1734⟩,(R Z2717 u124 124),Z3712⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z5682,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1928,(R (R Z7136 u30 30) u64 64),Z1928,Z1928⟩,(R Z2884 u64 64),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4844 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z5854 u124 124),Z1182,Z1182⟩,Z2207,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z279 u78 78),(R (R Z5224 u23 23) u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1423 91),Z6286,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3471⟩,⟨⟨Z546,(R Z5373 u106 106),Z546,Z546⟩,⟨Z1788,(R Z6662 u111 111),Z1788,Z1788⟩,(R u117 Z2739 117),Z3741⟩,⟨⟨Z894,(R Z5733 u112 112),Z894,Z894⟩,⟨Z1974,(R Z7339 u46 46),Z1974,Z1974⟩,(R u57 Z2927 57),(R (R (R Z4216 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4871 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1268 121),(R Z6014 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2245,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z5259 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1531,Z6426,Z1531,Z1531⟩,Z2608,Z3570⟩,⟨⟨(R Z595 u80 80),(R Z5412 u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u4 Z1828 4),Z6725,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2758 53),Z3806⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2024 u111 111),(R (R Z7648 u30 30) u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2945 121),(R (R Z4561 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4890 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1329,Z6102,Z1329,Z1329⟩,(R Z2319 u46 46),Z3341⟩,⟨⟨(R u65 Z424 65),(R (R Z5279 u23 23) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6506,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,Z2666,Z3639⟩,⟨⟨Z657,(R Z5567 u112 112),Z657,Z657⟩,⟨(R u68 Z1864 68),(R Z6916 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2807 53),Z3861⟩,⟨⟨(R u68 Z1013 68),(R Z5797 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2059,(R Z7736 u30 30),Z2059,Z2059⟩,Z2999,(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4781 u23 23) u78 78) u87 87) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5831,Z1105,Z1105⟩,⟨Z2140,(R (R Z7845 u46 46) u64 64),Z2140,Z2140⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z237,Z5163,Z237,Z237⟩,⟨(R u91 Z1387 91),(R Z6218 u46 46),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2407,Z3418⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5302 u23 23) u87 87),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1741,Z6610,Z1741,Z1741⟩,(R u53 Z2724 53),Z3719⟩,⟨⟨(R u1 Z828 1),(R Z5692 u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1949 u46 46),(R Z7155 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2902,(R (R (R Z3981 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4852 u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1221,(R Z5872 u124 124),Z1221,Z1221⟩,Z2219,Z3202⟩,⟨⟨(R u79 Z316 79),(R (R (R Z5228 u23 23) u87 87) u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1469 u30 30),(R Z6362 u30 30),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 (R u117 Z2550 117) 121),Z3495⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z5390 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1802,(R Z6678 u111 111),Z1802,Z1802⟩,(R u117 Z2744 117),Z3759⟩,⟨⟨Z911,Z5746,Z911,Z911⟩,⟨Z1982,(R Z7391 u64 64),Z1982,Z1982⟩,(R u121 Z2931 121),(R (R Z4247 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4876 u78 78) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2258,(R Z3260 u111 111)⟩,⟨⟨(R u68 Z372 68),(R (R Z5263 u23 23) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6450,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2623,Z3593⟩,⟨⟨Z618,(R Z5535 u112 112),Z618,Z618⟩,⟨(R u4 Z1836 4),(R Z6825 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2762 53),Z3828⟩,⟨⟨(R u4 Z984 4),(R (R Z5780 u106 106) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2029 u111 111),(R Z7656 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2949 57),Z4600⟩⟩,⟨⟨⟨Z175,(R Z4897 u78 78),Z175,Z175⟩,⟨Z1333,Z6126,Z1333,Z1333⟩,(R Z2342 u111 111),Z3355⟩,⟨⟨(R u65 Z431 65),(R (R Z5284 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),Z6526,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2671,Z3647⟩,⟨⟨(R u79 Z743 79),(R Z5574 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u53 Z1879 53),(R Z7008 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2820 53),Z3866⟩,⟨⟨(R u53 Z1032 53),Z5802,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2078 u112 112),(R (R Z7744 u30 30) u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3010 57),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4793 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R (R Z5840 u112 112) u124 124),Z1116,Z1116⟩,⟨(R Z2159 u46 46),(R (R Z7851 u46 46) u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z249,(R Z5174 u112 112),Z249,Z249⟩,⟨(R u91 Z1393 91),Z6246,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2415,Z3425⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5307 u23 23) u87 87) u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1761,(R Z6626 u64 64),Z1761,Z1761⟩,(R u53 Z2728 53),Z3727⟩,⟨⟨Z864,(R Z5708 u106 106),Z864,Z864⟩,⟨Z1961,(R (R Z7169 u46 46) u64 64),Z1961,Z1961⟩,Z2906,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4859 u78 78) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5978,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R Z2236 u111 111),Z3206⟩,⟨⟨(R u4 Z335 4),(R (R Z5234 u23 23) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1476,Z6382,Z1476,Z1476⟩,Z2581,Z3527⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z5400 u112 112) u124 124),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1813,(R (R Z6690 u46 46) u111 111),Z1813,Z1813⟩,(R u117 Z2749 117),Z3776⟩,⟨⟨Z917,(R Z5755 u106 106),Z917,Z917⟩,⟨Z1995,(R (R Z7629 u46 46) u64 64),Z1995,Z1995⟩,(R u121 Z2936 121),(R Z4487 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4882 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,(R Z6062 u30 30),Z1302,Z1302⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5270 u23 23) u87 87) u106 106) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z6456 u30 30),Z1553,Z1553⟩,Z2645,Z3613⟩,⟨⟨(R u79 Z638 79),(R Z5552 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u68 Z1851 68),(R (R Z6844 u30 30) u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2783 117),Z3835⟩,⟨⟨(R u4 Z990 4),(R (R Z5787 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2038,(R (R Z7682 u46 46) u111 111),Z2038,Z2038⟩,(R u57 Z2953 57),Z4619⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5062 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1337,Z6146,Z1337,Z1337⟩,(R Z2347 u111 111),Z3375⟩,⟨⟨Z453,(R (R (R Z5289 u23 23) u87 87) u124 124),Z453,Z453⟩,⟨(R u65 Z1703 65),(R Z6542 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2681,Z3684⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R Z5585 u124 124),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u117 Z1905 117),(R Z7085 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2843 117),Z3875⟩,⟨⟨(R u117 Z1059 117),Z5807,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2082 u112 112),(R (R Z7762 u30 30) u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z3037 121),(R (R Z4761 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4774 u23 23) u78 78) u87 87) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1082,(R Z5815 u124 124),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3060⟩,⟨⟨(R u65 Z212 65),(R Z5081 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1372 91),(R Z6166 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2398 u78 78) u112 112),Z3384⟩,⟨⟨Z466,(R (R (R (R Z5295 u23 23) u87 87) u112 112) u124 124),Z466,Z466⟩,⟨Z1724,(R (R Z6558 u30 30) u111 111),Z1724,Z1724⟩,(R Z2714 u124 124),Z3707⟩,⟨⟨(R u32 (R u16 Z772 16) 32),Z5678,(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u117 Z1914 117),(R Z7128 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4838 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z5849 u112 112),Z1126,Z1126⟩,Z2194,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5205 u23 23) u87 87) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1413 32),Z6270,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u16 Z2463 16),Z3451⟩,⟨⟨(R u79 Z532 79),(R Z5333 u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1776,Z6646,Z1776,Z1776⟩,(R u53 Z2736 53),Z3737⟩,⟨⟨Z885,Z5724,Z885,Z885⟩,⟨Z1971,(R (R Z7289 u46 46) u64 64),Z1971,Z1971⟩,(R u57 Z2920 57),Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4868 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1254 57),Z6002,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2241 u111 111),(R Z3232 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5256 u23 23) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1497,(R Z6410 u30 30),Z1497,Z1497⟩,Z2602,Z3564⟩,⟨⟨(R u68 Z586 68),(R Z5405 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1822 4),(R Z6702 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2755 53),Z3787⟩,⟨⟨(R Z966 u87 87),(R Z5767 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2009,(R Z7645 u30 30),Z2009,Z2009⟩,(R u121 Z2942 121),Z4546⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4887 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,(R Z6086 u46 46),Z1326,Z1326⟩,Z2295,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z6490 u64 64),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,Z2660,Z3632⟩,⟨⟨(R Z650 u78 78),Z5561,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1860 68),(R (R Z6880 u46 46) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2788 117),Z3858⟩,⟨⟨(R u68 Z1008 68),Z5794,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2054,(R (R Z7696 u30 30) u64 64),Z2054,Z2054⟩,(R u121 Z2979 121),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4778 u23 23) u78 78) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),Z5823,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2126 121),(R Z7833 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5141 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1376 91),Z6206,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2403,Z3413⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5299 u23 23) u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1735,(R Z6586 u46 46),Z1735,Z1735⟩,(R Z2718 u124 124),Z3713⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z5687 u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1937,(R Z7141 u46 46),Z1937,Z1937⟩,(R Z2885 u64 64),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4845 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1197 32),Z5864,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2210,Z3196⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5225 u23 23) u87 87) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6290 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u57 (R u53 Z2518 53) 57),Z3472⟩,⟨⟨(R u4 Z548 4),(R (R Z5379 u106 106) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1789,Z6666,Z1789,Z1789⟩,(R u117 Z2740 117),Z3754⟩,⟨⟨Z895,(R Z5734 u112 112),Z895,Z895⟩,⟨Z1975,(R Z7357 u30 30),Z1975,Z1975⟩,(R u57 Z2928 57),(R (R (R Z4226 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4873 u78 78) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),(R Z6018 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2248,Z3237⟩,⟨⟨(R u68 Z361 68),(R (R Z5260 u23 23) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1533,Z6430,Z1533,Z1533⟩,Z2610,Z3585⟩,⟨⟨Z599,(R Z5416 u124 124),Z599,Z599⟩,⟨(R u4 Z1831 4),(R Z6738 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2759 53),Z3823⟩,⟨⟨(R u4 Z978 4),(R (R Z5772 u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2025 u111 111),(R (R Z7649 u30 30) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2946,(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4891 u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1330,Z6114,Z1330,Z1330⟩,(R Z2320 u46 46),Z3351⟩,⟨⟨(R u65 Z427 65),(R (R Z5281 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6510,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,Z2667,Z3642⟩,⟨⟨(R u16 Z663 16),(R Z5568 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1865,(R Z6970 u64 64),Z1865,Z1865⟩,(R u53 Z2808 53),Z3862⟩,⟨⟨(R u68 Z1015 68),(R Z5798 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2068,(R (R Z7737 u30 30) u46 46),Z2068,Z2068⟩,(R u57 Z3000 57),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4782 u23 23) u78 78) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5833,Z1108,Z1108⟩,⟨Z2151,(R (R Z7847 u64 64) u111 111),Z2151,Z2151⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z242,(R Z5165 u112 112),Z242,Z242⟩,⟨(R u91 Z1389 91),(R Z6222 u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2409,Z3420⟩,⟨⟨(R Z515 u15 15),(R (R Z5303 u23 23) u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1744,(R Z6614 u46 46),Z1744,Z1744⟩,(R u53 Z2725 53),Z3722⟩,⟨⟨(R u65 Z840 65),Z5700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,(R Z7159 u46 46),Z1952,Z1952⟩,Z2903,(R (R (R Z3982 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4853 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1224,Z5954,Z1224,Z1224⟩,Z2223,Z3203⟩,⟨⟨(R u79 Z322 79),(R (R Z5230 u23 23) u87 87),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1470 u30 30),Z6370,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 (R u117 Z2551 117) 121),Z3498⟩,⟨⟨(R u4 Z560 4),(R Z5397 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1803,Z6682,Z1803,Z1803⟩,(R u117 Z2745 117),Z3762⟩,⟨⟨Z913,Z5748,Z913,Z913⟩,⟨Z1984,(R Z7502 u30 30),Z1984,Z1984⟩,(R u121 Z2932 121),(R (R Z4251 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4877 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1280 121),Z6050,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2264,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z373 68),(R (R Z5266 u23 23) u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6453 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2634,Z3594⟩,⟨⟨Z619,Z5540,Z619,Z619⟩,⟨(R u4 Z1837 4),(R Z6835 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2763 53),Z3829⟩,⟨⟨(R u4 Z986 4),(R Z5781 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z7674 u46 46),Z2030,Z2030⟩,(R u57 Z2950 57),Z4604⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4898 u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1334,(R Z6130 u30 30),Z1334,Z1334⟩,(R Z2344 u111 111),Z3357⟩,⟨⟨Z436,(R (R (R Z5285 u23 23) u87 87) u112 112),Z436,Z436⟩,⟨(R u65 Z1694 65),(R Z6530 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2675,Z3651⟩,⟨⟨(R u79 Z745 79),Z5575,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u53 Z1885 53),(R Z7027 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2833 117),Z3868⟩,⟨⟨(R u53 Z1041 53),Z5803,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2079,(R (R Z7747 u30 30) u64 64),Z2079,Z2079⟩,(R u57 Z3011 57),(R (R (R Z4751 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4794 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z5842 u112 112),Z1119,Z1119⟩,Z2160,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z250,(R Z5176 u112 112),Z250,Z250⟩,⟨Z1394,Z6250,Z1394,Z1394⟩,Z2418,Z3427⟩,⟨⟨Z523,(R (R Z5308 u23 23) u87 87),Z523,Z523⟩,⟨(R Z1762 u106 106),Z6630,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2729 53),Z3729⟩,⟨⟨Z873,(R (R Z5710 u106 106) u112 112),Z873,Z873⟩,⟨Z1963,(R Z7228 u30 30),Z1963,Z1963⟩,Z2907,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5982,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R Z2237 u111 111),Z3207⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z5247 u23 23) u87 87),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1479,(R Z6386 u46 46),Z1479,Z1479⟩,Z2582,Z3531⟩,⟨⟨(R u4 Z566 4),(R Z5401 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1814,(R Z6694 u46 46),Z1814,Z1814⟩,(R u117 Z2750 117),Z3778⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z5756 u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1998,(R Z7633 u30 30),Z1998,Z1998⟩,(R u121 Z2937 121),Z4506⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4883 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1310 u30 30),Z6070,(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R (R Z2290 u106 106) u112 112),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1557 32),Z6462,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2646,Z3614⟩,⟨⟨(R u79 Z639 79),Z5554,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1853 68),(R (R Z6847 u30 30) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2784 117),Z3837⟩,⟨⟨(R u68 Z999 68),(R Z5789 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,(R (R Z7684 u46 46) u64 64),Z2044,Z2044⟩,(R u57 Z2954 57),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5065 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1338,Z6150,Z1338,Z1338⟩,Z2382,Z3376⟩,⟨⟨Z459,(R (R Z5290 u23 23) u87 87),Z459,Z459⟩,⟨Z1712,(R Z6546 u30 30),Z1712,Z1712⟩,Z2693,Z3689⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z5656 u112 112),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u117 Z1907 117),(R Z7108 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2844 117),Z3876⟩,⟨⟨(R u117 Z1067 117),(R Z5808 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2083,Z2083⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4768 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4775 u23 23) u78 78) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1088,(R Z5817 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R (R Z7795 u64 64) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3072⟩,⟨⟨(R u65 Z213 65),(R Z5108 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1373 91),Z6178,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2399 u78 78) u106 106),Z3385⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5296 u23 23) u87 87) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1726,(R Z6562 u30 30),Z1726,Z1726⟩,Z2715,Z3708⟩,⟨⟨(R u16 Z773 16),Z5679,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u117 Z1917 117),(R (R Z7133 u30 30) u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4842 u78 78) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1127,(R (R Z5851 u112 112) u124 124),Z1127,Z1127⟩,Z2196,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z5207 u23 23) u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1418 u27 27),Z6274,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u16 Z2472 16),Z3469⟩,⟨⟨(R u91 Z535 91),(R Z5356 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1782,Z6654,Z1782,Z1782⟩,(R u117 Z2737 117),Z3738⟩,⟨⟨Z888,(R Z5725 u112 112),Z888,Z888⟩,⟨Z1972,(R (R Z7291 u64 64) u111 111),Z1972,Z1972⟩,(R u57 Z2921 57),Z4184⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4869 u78 78) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1256 u27 27),Z6006,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2242,(R Z3233 u64 64)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z5257 u23 23) u87 87),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1498,Z6418,Z1498,Z1498⟩,Z2606,Z3566⟩,⟨⟨(R u68 Z587 68),Z5408,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1825 4),(R (R Z6706 u64 64) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2756 53),Z3789⟩,⟨⟨Z970,(R (R Z5768 u106 106) u112 112),Z970,Z970⟩,⟨Z2010,(R Z7646 u30 30),Z2010,Z2010⟩,(R u121 Z2943 121),Z4547⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4888 u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1327,Z6094,Z1327,Z1327⟩,(R Z2316 u46 46),Z3337⟩,⟨⟨(R u65 Z421 65),(R (R Z5277 u23 23) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1611 32),(R Z6494 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2661,Z3633⟩,⟨⟨(R u16 Z653 16),Z5564,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u68 Z1862 68),(R Z6883 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2789 117),Z3859⟩,⟨⟨(R u68 Z1010 68),Z5795,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,(R Z7719 u46 46),Z2055,Z2055⟩,(R u121 Z2981 121),(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4779 u23 23) u78 78) u87 87),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u30 30),(R Z5825 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),(R (R Z7839 u46 46) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3078 u64 64)⟩,⟨⟨Z225,(R Z5152 u106 106),Z225,Z225⟩,⟨(R u91 Z1377 91),Z6210,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2404,Z3415⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5300 u23 23) u87 87) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1736,Z6602,Z1736,Z1736⟩,(R u53 Z2721 53),Z3715⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z5689 u112 112),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R Z1945 u46 46),(R Z7144 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2892,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4846 u78 78) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1202 32),Z5865,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2212,Z3197⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z5226 u23 23) u87 87),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1447,Z6350,Z1447,Z1447⟩,(R u121 (R u117 Z2538 117) 121),Z3489⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5381 u106 106),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1790,(R Z6670 u64 64),Z1790,Z1790⟩,(R u117 Z2741 117),Z3756⟩,⟨⟨Z899,(R Z5737 u112 112),Z899,Z899⟩,⟨Z1976,(R Z7373 u46 46),Z1976,Z1976⟩,(R u57 Z2929 57),(R (R (R Z4228 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4874 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6022,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2254,(R Z3258 u111 111)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5261 u23 23) u87 87) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1535,(R Z6434 u46 46),Z1535,Z1535⟩,Z2611,Z3589⟩,⟨⟨Z607,(R Z5525 u112 112),Z607,Z607⟩,⟨(R u4 Z1833 4),(R Z6744 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2760 53),Z3826⟩,⟨⟨(R u4 Z980 4),(R (R Z5773 u106 106) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2027 u111 111),(R Z7650 u30 30),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2947 57),(R Z4593 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4894 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1331,Z6118,Z1331,Z1331⟩,Z2321,Z3352⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6514,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z2668,Z3644⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5570 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1871,(R Z6972 u30 30),Z1871,Z1871⟩,(R u53 Z2809 53),Z3863⟩,⟨⟨(R u68 Z1016 68),(R (R Z5799 u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2072,(R (R Z7740 u30 30) u64 64),Z2072,Z2072⟩,(R u57 Z3001 57),(R Z4683 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4783 u23 23) u78 78) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R Z5838 u112 112),Z1113,Z1113⟩,⟨Z2152,(R Z7848 u64 64),Z2152,Z2152⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z243,(R Z5172 u112 112),Z243,Z243⟩,⟨(R u91 Z1390 91),Z6226,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2412,Z3422⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z5304 u23 23) u87 87) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1750,(R Z6618 u111 111),Z1750,Z1750⟩,(R u53 Z2726 53),Z3725⟩,⟨⟨(R u65 Z843 65),Z5701,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7160 u111 111),Z1954,Z1954⟩,Z2904,(R (R (R Z3983 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4855 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5958,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2224,Z3204⟩,⟨⟨(R Z330 u87 87),(R (R (R Z5232 u23 23) u87 87) u124 124),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1471 u30 30),Z6374,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2560,Z3500⟩,⟨⟨(R u4 Z561 4),(R Z5398 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1805,(R Z6685 u64 64),Z1805,Z1805⟩,(R u117 Z2747 117),Z3763⟩,⟨⟨Z914,Z5749,Z914,Z914⟩,⟨Z1985,(R (R Z7563 u46 46) u64 64),Z1985,Z1985⟩,(R u121 Z2933 121),(R Z4485 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4878 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,Z6054,Z1288,Z1288⟩,Z2266,Z3292⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6454 u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2635,Z3595⟩,⟨⟨(R Z621 u15 15),(R Z5546 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1838 4),(R Z6839 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2781 117),Z3830⟩,⟨⟨(R u4 Z987 4),(R Z5782 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2032,(R Z7678 u46 46),Z2032,Z2032⟩,(R u57 Z2951 57),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4900 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1335,Z6138,Z1335,Z1335⟩,(R Z2345 u111 111),Z3359⟩,⟨⟨Z440,(R (R Z5287 u23 23) u87 87),Z440,Z440⟩,⟨(R u65 Z1698 65),(R Z6534 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2677,Z3671⟩,⟨⟨(R u79 Z748 79),Z5579,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u53 Z1888 53),(R (R Z7033 u46 46) u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2834 117),Z3873⟩,⟨⟨(R u117 Z1056 117),(R Z5804 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2080 u112 112),(R Z7754 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z3013 57),(R Z4757 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4796 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5843 u112 112),Z1121,Z1121⟩,(R Z2161 u46 46),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z251,(R Z5177 u112 112),Z251,Z251⟩,⟨(R u32 Z1407 32),(R Z6254 u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R Z2423 u15 15),Z3428⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z5309 u23 23) u87 87),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1763 u106 106),Z6634,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2732 53),Z3732⟩,⟨⟨Z877,Z5717,Z877,Z877⟩,⟨Z1965,(R (R Z7254 u30 30) u111 111),Z1965,Z1965⟩,Z2908,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4862 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1234 u96 96),Z5986,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2238 u111 111),Z3209⟩,⟨⟨(R u4 Z341 4),(R (R Z5249 u23 23) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,Z6394,Z1487,Z1487⟩,Z2585,Z3550⟩,⟨⟨(R u68 Z574 68),(R Z5402 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1815,(R (R Z6697 u46 46) u64 64),Z1815,Z1815⟩,(R u117 Z2751 117),Z3780⟩,⟨⟨(R Z941 u27 27),(R (R Z5758 u106 106) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2003,(R Z7639 u46 46),Z2003,Z2003⟩,(R u121 Z2938 121),Z4508⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4884 u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1311 u30 30),Z6074,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6470,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,Z2647,Z3615⟩,⟨⟨(R u79 Z640 79),Z5557,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u68 Z1854 68),(R Z6859 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2785 117),Z3839⟩,⟨⟨(R u68 Z1002 68),Z5790,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2051,(R Z7687 u64 64),Z2051,Z2051⟩,(R u57 Z2955 57),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5066 u23 23) u87 87) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1339,(R Z6154 u46 46),Z1339,Z1339⟩,(R (R Z2395 u106 106) u112 112),Z3378⟩,⟨⟨Z461,(R (R (R Z5292 u23 23) u87 87) u112 112),Z461,Z461⟩,⟨Z1718,(R Z6549 u30 30),Z1718,Z1718⟩,Z2698,Z3691⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),Z5661,(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u117 Z1909 117),(R Z7114 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2846 117),Z3877⟩,⟨⟨(R u117 Z1069 117),Z5810,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3039 121),(R (R (R Z4770 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4776 u23 23) u78 78) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,(R Z5819 u112 112),Z1095,Z1095⟩,⟨(R u121 Z2123 121),(R (R Z7812 u46 46) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z214 65),Z5130,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1374 91),(R Z6194 u30 30),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3386⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5297 u23 23) u87 87) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1729,(R (R Z6566 u30 30) u64 64),Z1729,Z1729⟩,(R Z2716 u124 124),Z3710⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z5680 u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1924,(R (R Z7134 u30 30) u111 111),Z1924,Z1924⟩,(R Z2883 u64 64),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1128,(R Z5852 u112 112),Z1128,Z1128⟩,Z2198,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z277,(R (R Z5223 u23 23) u87 87),Z277,Z277⟩,⟨(R u91 Z1422 91),(R Z6278 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2475 u46 46) u64 64),Z3470⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z5366 u112 112),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1787,(R Z6658 u46 46),Z1787,Z1787⟩,(R u117 Z2738 117),Z3739⟩,⟨⟨Z890,Z5731,Z890,Z890⟩,⟨Z1973,(R Z7333 u30 30),Z1973,Z1973⟩,(R u57 Z2922 57),(R (R (R Z4214 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4870 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6010,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2243,(R Z3234 u64 64)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z5258 u23 23) u87 87) u106 106),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1499,Z6422,Z1499,Z1499⟩,Z2607,Z3568⟩,⟨⟨(R u68 Z592 68),(R Z5409 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),(R Z6710 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2757 53),Z3801⟩,⟨⟨(R u4 Z973 4),(R (R Z5769 u106 106) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2013,(R Z7647 u30 30),Z2013,Z2013⟩,(R u121 Z2944 121),Z4551⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4889 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1328,(R Z6098 u64 64),Z1328,Z1328⟩,(R Z2318 u46 46),Z3339⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5278 u23 23) u87 87) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6502,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,Z2665,Z3637⟩,⟨⟨(R u16 Z654 16),(R Z5566 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u68 Z1863 68),(R Z6898 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2806,Z3860⟩,⟨⟨(R u68 Z1012 68),(R Z5796 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2056,(R (R Z7729 u46 46) u64 64),Z2056,Z2056⟩,(R (R Z2998 u106 106) u124 124),(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4780 u23 23) u78 78) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5830,Z1104,Z1104⟩,⟨(R Z2131 u106 106),(R (R Z7843 u46 46) u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z228,(R Z5158 u112 112),Z228,Z228⟩,⟨(R u91 Z1384 91),Z6214,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2406,Z3417⟩,⟨⟨Z493,(R (R Z5301 u23 23) u87 87),Z493,Z493⟩,⟨Z1738,Z6606,Z1738,Z1738⟩,(R u53 Z2722 53),Z3716⟩,⟨⟨(R u1 Z814 1),(R Z5691 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),(R Z7148 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2895,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4851 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1205 u23 23),(R Z5866 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,Z2213,Z3200⟩,⟨⟨(R Z303 u15 15),(R (R Z5227 u23 23) u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1464,Z6358,Z1464,Z1464⟩,(R u121 (R u117 Z2544 117) 121),Z3493⟩,⟨⟨(R u4 Z555 4),(R Z5387 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1796,(R Z6674 u46 46),Z1796,Z1796⟩,(R u117 Z2742 117),Z3758⟩,⟨⟨Z908,Z5745,Z908,Z908⟩,⟨Z1977,(R Z7388 u46 46),Z1977,Z1977⟩,(R u121 Z2930 121),(R (R Z4246 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4875 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6026 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2256,Z3259⟩,⟨⟨(R u68 Z367 68),(R (R Z5262 u23 23) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1544,Z6442,Z1544,Z1544⟩,Z2613,Z3591⟩,⟨⟨Z609,Z5530,Z609,Z609⟩,⟨(R u4 Z1834 4),(R Z6819 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2761 53),Z3827⟩,⟨⟨(R u4 Z982 4),(R (R Z5776 u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2028 u111 111),(R (R Z7651 u30 30) u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2948 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4895 u78 78) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1332,Z6122,Z1332,Z1332⟩,Z2328,Z3353⟩,⟨⟨(R u65 Z430 65),(R (R Z5283 u23 23) u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z6518 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2670,Z3645⟩,⟨⟨(R u79 Z742 79),(R Z5571 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1874 53),(R Z6991 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2817 53),Z3864⟩,⟨⟨Z1023,(R Z5801 u112 112),Z1023,Z1023⟩,⟨(R Z2077 u112 112),(R Z7743 u30 30),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z3002 57),Z4705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4792 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5839 u112 112),Z1114,Z1114⟩,⟨(R Z2157 u46 46),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z248,(R Z5173 u112 112),Z248,Z248⟩,⟨(R u91 Z1391 91),Z6238,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2413,Z3424⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5305 u23 23) u87 87),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1760 u106 106),Z6622,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2727 53),Z3726⟩,⟨⟨(R u65 Z849 65),Z5704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,(R Z7166 u64 64),Z1955,Z1955⟩,Z2905,(R (R (R Z3984 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4858 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5974,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2225,Z3205⟩,⟨⟨Z334,(R (R Z5233 u23 23) u87 87),Z334,Z334⟩,⟨(R Z1472 u30 30),Z6378,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2576,Z3505⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5399 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1808,(R Z6686 u64 64),Z1808,Z1808⟩,(R u117 Z2748 117),Z3775⟩,⟨⟨Z915,(R (R Z5754 u106 106) u112 112),Z915,Z915⟩,⟨Z1986,(R Z7568 u30 30),Z1986,Z1986⟩,(R u121 Z2934 121),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4879 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1296,Z6058,Z1296,Z1296⟩,Z2267,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z387,(R (R (R Z5269 u23 23) u87 87) u106 106),Z387,Z387⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6455 u30 30),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2639,Z3596⟩,⟨⟨(R u79 Z637 79),(R Z5549 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1848 68),(R Z6843 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2782 117),Z3833⟩,⟨⟨(R u4 Z989 4),(R Z5785 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2033,(R Z7681 u64 64),Z2033,Z2033⟩,(R u57 Z2952 57),Z4615⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4903 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1336,Z6142,Z1336,Z1336⟩,Z2346,Z3373⟩,⟨⟨Z447,(R (R Z5288 u23 23) u87 87),Z447,Z447⟩,⟨(R u65 Z1700 65),(R Z6538 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2680,Z3675⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z5580,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u117 Z1900 117),(R Z7036 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2835 117),Z3874⟩,⟨⟨(R u117 Z1058 117),Z5806,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2081 u112 112),(R (R Z7760 u30 30) u111 111),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z3036 121),(R Z4760 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4815 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5846 u112 112),Z1124,Z1124⟩,(R Z2162 u46 46),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z254,(R Z5184 u124 124),Z254,Z254⟩,⟨Z1409,Z6262,Z1409,Z1409⟩,Z2459,Z3430⟩,⟨⟨(R u91 Z529 91),(R (R (R Z5311 u23 23) u87 87) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1764 u106 106),(R Z6638 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2734 53),Z3733⟩,⟨⟨Z879,(R Z5718 u112 112),Z879,Z879⟩,⟨Z1966,(R Z7283 u46 46),Z1966,Z1966⟩,Z2909,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5990 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2239,Z3211⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z5250 u23 23) u87 87),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1495,(R Z6398 u64 64),Z1495,Z1495⟩,Z2600,Z3555⟩,⟨⟨(R u68 Z580 68),Z5403,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1817,(R (R Z6698 u46 46) u64 64),Z1817,Z1817⟩,(R u117 Z2752 117),Z3782⟩,⟨⟨(R u91 Z952 91),(R Z5760 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2004,(R Z7643 u30 30),Z2004,Z2004⟩,(R u121 Z2939 121),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4885 u78 78) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,Z6078,Z1316,Z1316⟩,(R (R Z2292 u106 106) u124 124),Z3319⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1592 91),(R Z6478 u46 46),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2649,Z3619⟩,⟨⟨(R u79 Z641 79),Z5558,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u68 Z1857 68),(R Z6874 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2786 117),Z3841⟩,⟨⟨(R u68 Z1004 68),Z5791,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2052,(R Z7691 u30 30),Z2052,Z2052⟩,(R u57 Z2956 57),(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5067 u23 23) u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1340,(R Z6158 u111 111),Z1340,Z1340⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3380⟩,⟨⟨Z462,(R (R (R Z5293 u23 23) u87 87) u112 112),Z462,Z462⟩,⟨Z1720,(R Z6550 u30 30),Z1720,Z1720⟩,Z2699,Z3692⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z5665 u106 106) u112 112),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u117 Z1911 117),(R Z7117 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2859,Z3878⟩,⟨⟨(R Z1070 u87 87),Z5812,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2089 57),(R Z7787 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4772 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22354 ok22354)
