import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s28871 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8926101532) (lf 7674566195271317061658) (lf 286725)) (node (lf 2214830105) (lf 138546787418140) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 1144016568389845050) (lf 14564270279) (lf 14564270279)) (node (lf 16175145169) (lf 124805710315558) (lf 16175145169) (lf 16175145169))) (node (node (lf 1646761) (lf 1144013269854748677) (lf 990910676015448096) (lf 1646761)) (node (lf 12550774955) (lf 8855392005370522796062) (lf 12550774955) (lf 12550774955)) (node (lf 134705007239381) (lf 1144030862041055310) (lf 134705007239381) (lf 134705007239381)) (node (lf 1024123) (lf 5682263784414951669772) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 1144030862511161428) (lf 1044956072177893432) (lf 10403094675)) (node (lf 33538930286629) (lf 9371900847131911159852) (lf 33538930286629) (lf 33538930286629)) (node (lf 745551) (lf 1035945570093285462) (lf 745551) (lf 745551)) (node (lf 3178789) (lf 5903624714399380570126) (lf 3178789) (lf 3178789))) (node (node (lf 120407194820755) (lf 954862082686615580) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 1035926878395613236) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108541313192) (lf 1022401787740766228) (lf 128108541313192) (lf 128108541313192)) (node (lf 3539291) (lf 738671706776043540) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 139646903238684) (lf 990896381961420826) (lf 1597575)) (node (lf 55528894341157) (lf 7822194193255813709854) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 1135009369001066554) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 1022424879901212728) (lf 2007267) (lf 2007267))) (node (node (lf 42334217674763) (lf 139646903238710) (lf 120957285400612) (lf 42334217674763)) (node (lf 97318390243469) (lf 1035914783767707678) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839052823) (lf 8053882958) (lf 5839052823) (lf 5839052823)) (node (lf 1139548161054703836) (lf 990874390789013516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117110136283283) (lf 126450683117573) (lf 7969930293024530235454) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 9372026947921477763116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523472927) (lf 1135033558256894052) (lf 8523472927) (lf 8523472927)) (node (lf 3244337) (lf 693632411967373326) (lf 3244337) (lf 3244337))) (node (node (lf 33537051025429) (lf 138546787041308) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 139646433067062) (lf 1564857) (lf 1564857)) (node (lf 2056429) (lf 1022418280549646358) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 855765297222090772) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 86870479110174) (lf 6789194540624220913696) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1080950779504148510) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027391120) (lf 963886874261880908) (lf 14027391120) (lf 14027391120)) (node (lf 8121131109) (lf 16846127164) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956875) (lf 8926298188) (lf 828759092486406192) (lf 9731956875)) (node (lf 855780697633505422) (lf 9297969755648862617644) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 66526426882133) (lf 8855401042256591503444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 738667308729532428) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 1144052852743716988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511025036863824265240) (lf 9297996781644673400884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076771388835266596) (lf 1022398488668962828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 936826793187835918) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 131948912148508) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1135024762163740726) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584194637) (lf 1130507970409906202) (lf 7584194637) (lf 7584194637)) (node (lf 3375481) (lf 7010456384819777716246) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598041) (lf 94566926106668) (lf 936836688792485920) (lf 598041)) (node (lf 7046897705) (lf 1080950779504328734) (lf 7046897705) (lf 7046897705)) (node (lf 14430134467) (lf 131948912345164) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 1044959921408114758) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 8926462030) (lf 7969930285327948841008) (lf 10805715087)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 12765696388194831515674) (lf 1035944470581657684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 882782497342455820) (lf 3227925) (lf 3227925))) (node (node (lf 10805780631) (lf 810742494416699420) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998013082) (lf 9371900851529957670964) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500755045) (lf 1022398488803180558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 990874391325884436) (lf 3342663) (lf 3342663))) (node (node (lf 105014166282395) (lf 116556286296092) (lf 105014166282395) (lf 105014166282395)) (node (lf 1035937878814244998) (lf 1144052852273938486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735119) (lf 1022431475360464928) (lf 8523735119) (lf 8523735119)) (node (lf 3383707) (lf 828744798835245078) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 119855693643804) (lf 990883187821690906) (lf 548871)) (node (lf 10805829777) (lf 1135033558256893980) (lf 10805829777) (lf 10805829777)) (node (lf 15638012101) (lf 8043744288718243676218) (lf 15638012101) (lf 15638012101)) (node (lf 8892402629997261095088) (lf 1022431475763118118) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812045835) (lf 8926101558) (lf 7969786163542802956324) (lf 1812045835)) (node (lf 1400971) (lf 8486466131094915432478) (lf 1400971) (lf 1400971)) (node (lf 121510330671253) (lf 1080981565829988430) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072827) (lf 6789068428839538032652) (lf 2072827) (lf 2072827))) (node (node (lf 12013723795) (lf 1035945568885194759) (lf 120959030247484) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 9298122878036193493036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1040471) (lf 9372026971011221946454) (lf 1040471) (lf 1040471)) (node (lf 3309861) (lf 5682272792713718054926) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 1080962874132037660) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564859) (lf 1144013269855305780) (lf 1564859) (lf 1564859)) (node (lf 893027) (lf 1022413882368851988) (lf 893027) (lf 893027)) (node (lf 3440993) (lf 747678906030800916) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 774706006386376734) (lf 8560181047596826542106) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 9371720695450234617886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535523106831) (lf 9372026955618059157562) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 124809335210040) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 102259816349703) (lf 990906278237306916) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 1144001175227400222) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 126451891093582) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783935) (lf 7674539165976971395084) (lf 17114783935) (lf 17114783935))) (node (node (lf 954862087049461892) (lf 139646903238756) (lf 8560262132181328658494) (lf 954862087049461892)) (node (lf 34638441930775) (lf 837768490630168628) (lf 34638441930775) (lf 34638441930775)) (node (lf 663585) (lf 138546787582052) (lf 663585) (lf 663585)) (node (lf 3424565) (lf 6493974567954688507918) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477261) (lf 963872580610506780) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515697) (lf 6711525430) (lf 1515697) (lf 1515697)) (node (lf 2056431) (lf 1022431474689376278) (lf 2056431) (lf 2056431)) (node (lf 3285391) (lf 120956211658772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 86870345056286) (lf 7674638256163890004000) (lf 581639)) (node (lf 15503515811) (lf 837756397344473118) (lf 15503515811) (lf 15503515811)) (node (lf 131955422724240) (lf 116556286296140) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566549) (lf 1130517868430622782) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 138547391594572) (lf 882802288551755824) (lf 1187857)) (node (lf 1071961176731336846) (lf 94563234922540) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8120901657) (lf 981901273710936148) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 990882087370522636) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 86865042718748) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1144013269854945332) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563297027211302) (lf 1022407284762116108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277117) (lf 7674701296663068655630) (lf 3277117) (lf 3277117))) (node (node (lf 17044242358287) (lf 117653516173340) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926090784102505085681668) (lf 1135026961187029046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 124809334964250) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 6789122477532624715798) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253511) (lf 94566926450732) (lf 7231979448788838760480) (lf 1253511)) (node (lf 15637749927) (lf 954849988058923038) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 1080990361923141708) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 138003474939984) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 138547525812302) (lf 855785088431390776) (lf 11879456909)) (node (lf 3691421747) (lf 94566053675052) (lf 3691421747) (lf 3691421747)) (node (lf 1126020867820241098) (lf 1144030862041350228) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211543) (lf 1044912086343712780) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 94563234840604) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 963869284357554228) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755017) (lf 1022407284896333838) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 990876590349172756) (lf 3490125) (lf 3490125))) (node (node (lf 87421577519247) (lf 1080981565829988380) (lf 87421577519247) (lf 87421577519247)) (node (lf 4899528773) (lf 1080966172667117626) (lf 4899528773) (lf 4899528773)) (node (lf 1958119) (lf 1044959918857977888) (lf 1958119) (lf 1958119)) (node (lf 3506559) (lf 972859988790181910) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 6711115783) (lf 828746997858500634) (lf 286739)) (node (lf 11208532131) (lf 1144046255204073500) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9298122885732774887482) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1022424879364341808) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 116557158711350) (lf 7231952429390097743908) (lf 11476770955)) (node (lf 24741897609229) (lf 9371909846634584522782) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 119853479051342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 117656804851798) (lf 936857579513495612) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1080958476085919788) (lf 101716973740197) (lf 101716973740197)) (node (lf 1040415) (lf 1035947767908565082) (lf 1040415) (lf 1040415)) (node (lf 3260711) (lf 675618013457858574) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952621714) (lf 102258474139676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2089151) (lf 1135009369000722486) (lf 2089151) (lf 2089151)) (node (lf 909387) (lf 1022425976996937748) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 990888684977258516) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106501) (lf 86870344695838) (lf 990910675612794906) (lf 106501)) (node (lf 6641602578041397330052) (lf 8855247890182446678046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465229) (lf 116553870327884) (lf 5436465229) (lf 5436465229)) (node (lf 2056403) (lf 124807723647036) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 1080966174076698682) (lf 828753594928267302) (lf 774698310208405636)) (node (lf 12819243175) (lf 810742496027377708) (lf 12819243175) (lf 12819243175)) (node (lf 1108004270019068102) (lf 1135039055815114830) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072817) (lf 6493974566855176880140) (lf 2072817) (lf 2072817))) (node (node (lf 84022336846697872777953286) (lf 1135033558256893957) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 1080962874132054068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827491) (lf 9372026979807314968678) (lf 827491) (lf 827491)) (node (lf 3424567) (lf 7674566188674247294990) (lf 3424567) (lf 3424567))) (node (node (lf 10478020867438799962124) (lf 1135009369000722460) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1597507) (lf 138546787237942) (lf 1597507) (lf 1597507)) (node (lf 1859755) (lf 1044959918186889238) (lf 1859755) (lf 1859755)) (node (lf 3457393) (lf 8560145015501272629268) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 1144001175697211422) (lf 828750296393383968) (lf 1630343)) (node (lf 3288670247) (lf 8855274911780210950174) (lf 3288670247) (lf 3288670247)) (node (lf 5704933395) (lf 1035945568885194828) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 1022431477776384068) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957263) (lf 117656670355534) (lf 1044931877553012784) (lf 5435957263)) (node (lf 1369155862660481064) (lf 1144008871808253996) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 119311374647496) (lf 9298140914424935563348) (lf 119311374647496) (lf 119311374647496)) (node (lf 3244301) (lf 7674638245168773726220) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 963857187447488540) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1035926877187457076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608413863) (lf 124803965485068) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 990900779202691086) (lf 3350935) (lf 3350935))) (node (node (lf 2080595983) (lf 131948912164892) (lf 2080595983) (lf 2080595983)) (node (lf 116561655931012) (lf 8053882934) (lf 116561655931012) (lf 116561655931012)) (node (lf 16175177901) (lf 1022408385615937568) (lf 16175177901) (lf 16175177901)) (node (lf 3375485) (lf 7674566193072293806102) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253509) (lf 98964972601396) (lf 990896382364074016) (lf 1253509)) (node (lf 12416589993) (lf 1035914782559551518) (lf 12416589993) (lf 12416589993)) (node (lf 12544308436063486623812) (lf 1144046255204073548) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 1044959922616074328) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252850316) (lf 963886877416013908) (lf 120958627577912) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 94564711514156) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 9298140915524447191126) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 8560145011103226118156) (lf 3326231) (lf 3326231))) (node (node (lf 14564139161) (lf 1080958476085461020) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 8486484157588052852788) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738601) (lf 124804099702798) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391829) (lf 720657308266528788) (lf 3391829) (lf 3391829))) (node (node (lf 7010483411371519295630) (lf 119853479051292) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436416069) (lf 954865381221711930) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992464) (lf 1022421580024102948) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 94566925828124) (lf 990896381692985366) (lf 94566925828124) (lf 94566925828124))))) (node (node (node (node (lf 1597573) (lf 8926461980) (lf 936833390257602586) (lf 1597573)) (node (lf 12013854883) (lf 6641602572536254922782) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 9298140900131284402234) (lf 14698504331) (lf 14698504331)) (node (lf 679987) (lf 124809335144496) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 131950455947318) (lf 855774093315112996) (lf 11476885643)) (node (lf 33538124849165) (lf 1035914782559731742) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106587207) (lf 1135026961187029070) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436586065690684) (lf 5682272791614206427148) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 83417800140907063963435012) (lf 1144031962157006934) (lf 120960775290940) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 8855473077860397006892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107553823) (lf 1135026961187274842) (lf 6107553823) (lf 6107553823)) (node (lf 3457325) (lf 990874390923231246) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 119852807667740) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 117653516156982) (lf 140200551866527) (lf 140200551866527)) (node (lf 614443) (lf 1044959918052671508) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 7674674278363839266836) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155205) (lf 963857190736281630) (lf 7674584212968361459744) (lf 1155205)) (node (lf 810742502202318980) (lf 86866519310366) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465169) (lf 131948912164940) (lf 5436465169) (lf 5436465169)) (node (lf 1728691) (lf 118753900298300) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 1144016568860000314) (lf 936839987327369254) (lf 1171471)) (node (lf 11476983951) (lf 8043591158634331406380) (lf 11476983951) (lf 11476983951)) (node (lf 1108004270018969750) (lf 1144052852273938510) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260675) (lf 7674566187574735667212) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 1144046255808168048) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136309) (lf 7896044232040197341236) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859747) (lf 9372081028500401651824) (lf 1859747) (lf 1859747)) (node (lf 3227961) (lf 7674638246268285353998) (lf 3227961) (lf 3227961))) (node (node (lf 34636831121435) (lf 117653516156956) (lf 34636831121435) (lf 34636831121435)) (node (lf 13624713411) (lf 1144030862041055286) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023323630321834) (lf 1022408385213284378) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424627) (lf 1044956069761974292) (lf 3424627) (lf 3424627)))) (node (node (node (lf 335879) (lf 94566925910060) (lf 8560118000500578123808) (lf 335879)) (node (lf 3825541157) (lf 86866653708318) (lf 3825541157) (lf 3825541157)) (node (lf 14698586323) (lf 1144031961552699468) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1044959921273897028) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 126450682937349) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 16174686381) (lf 8043618180232095678508) (lf 16174686381) (lf 16174686381)) (node (lf 119311374549144) (lf 116556286427220) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 7010591487311040937996) (lf 3244303) (lf 3244303))) (node (node (lf 3825475609) (lf 1080950779503951900) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276699) (lf 1144013269854961716) (lf 105015911276699) (lf 105015911276699)) (node (lf 8781695141208057757862) (lf 1022431474018287628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 6789077440436839301140) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 963886874261880860) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 1144040757645852726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 1022421579755667488) (lf 8523751535) (lf 8523751535)) (node (lf 3473789) (lf 747680005542428694) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384593) (lf 98964972798004) (lf 7674737335355692335136) (lf 1384593)) (node (lf 3959791659) (lf 1144001175227056158) (lf 3959791659) (lf 3959791659)) (node (lf 121510599237843) (lf 963886874261880910) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466164280) (lf 5903597691702104670220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 1080980467862077524) (lf 990899682509619256) (lf 3422724115)) (node (lf 12550824099) (lf 1144008871808450604) (lf 12550824099) (lf 12550824099)) (node (lf 138553297944788) (lf 117655798054998) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178785) (lf 990906276626694156) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 98959670804508) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570745373) (lf 1080962874132430900) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789404841) (lf 1022435872199081998) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359067) (lf 7969714097152671875092) (lf 3359067) (lf 3359067))) (node (node (lf 855771900802154638) (lf 1144034160575987740) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7047094345) (lf 1035930175722340410) (lf 7047094345) (lf 7047094345)) (node (lf 16175194345) (lf 124809335046180) (lf 16175194345) (lf 16175194345)) (node (lf 98965106622492) (lf 8560226081394077073430) (lf 98965106622492) (lf 98965106622492)))))) (node (node (node (node (node (lf 90119) (lf 8926117916) (lf 7969714100451206758426) (lf 90119)) (node (lf 2214830097) (lf 139646433263644) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 8043735281518988918842) (lf 15638012103) (lf 15638012103)) (node (lf 16175145137) (lf 1022424878693253158) (lf 16175145137) (lf 16175145137))) (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 1044956070567280672) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 954849990474891294) (lf 11611234443) (lf 11611234443)) (node (lf 121510599237781) (lf 981902372551442510) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040507) (lf 5903624713299868942348) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1144030862645379156) (lf 882809985133166652) (lf 12013707411)) (node (lf 33538930286613) (lf 8043744281021662281772) (lf 33538930286613) (lf 33538930286613)) (node (lf 1040475) (lf 9298194958719975735382) (lf 1040475) (lf 1040475)) (node (lf 3195173) (lf 666610814203101198) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776331) (lf 963869282075574300) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705567) (lf 9371981916323250487348) (lf 69823216705567) (lf 69823216705567)) (node (lf 1080992019110232232) (lf 1022405086275698708) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244383) (lf 7010501419716539875348) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1204363) (lf 139646432673799) (lf 8560145018799807512602) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 774706004037566494) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 1144016568390025274) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 936849884207251512) (lf 2007251) (lf 2007251))) (node (node (lf 42333143965709) (lf 139646432886791) (lf 1044925280483246116) (lf 42333143965709)) (node (lf 792728653582860428) (lf 1080950780041494558) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748167) (lf 138546787418190) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 5903651734897633214476) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 126452763508836) (lf 990906279982137406) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 1135001672419835948) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12913288354633530064926) (lf 1144040757645852772) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3260721) (lf 7010456380421731205134) (lf 3260721) (lf 3260721))) (node (node (lf 33537051025421) (lf 139646432886812) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 116553870327862) (lf 1564849) (lf 1564849)) (node (lf 1941707) (lf 124804636573718) (lf 1941707) (lf 1941707)) (node (lf 3359083) (lf 882786895388966932) (lf 3359083) (lf 3359083)))) (node (node (node (lf 122887) (lf 1035914784774340638) (lf 792721499374354464) (lf 122887)) (node (lf 10847144912192706764806) (lf 86869472100382) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131955422724240) (lf 116554944118860) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131093) (lf 127558583386172) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671497359) (lf 131950321729612) (lf 7674674293757002055728) (lf 10671497359)) (node (lf 1071961176731369638) (lf 9371756731943835041836) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8120901719) (lf 963886876543598676) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 7231862344203410636812) (lf 3178761) (lf 3178761))) (node (node (lf 963853893275631750) (lf 1144052852877934716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 9371783757939645825076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731273252903) (lf 1022399588180606988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 972855590743670798) (lf 3440955) (lf 3440955))) (node (node (lf 34636831121423) (lf 8053686300) (lf 34636831121423) (lf 34636831121423)) (node (lf 46734412161093) (lf 1144031961552699446) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194605) (lf 1022424877887946778) (lf 7584194605) (lf 7584194605)) (node (lf 3408249) (lf 7674539171474529533974) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598057) (lf 954857687928700972) (lf 972865486348320800) (lf 598057)) (node (lf 11342766245) (lf 86869472280606) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 8053882956) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 972891875365814352) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 9060679758) (lf 990906279042613296) (lf 11879456911)) (node (lf 11879686289) (lf 94563235102764) (lf 11879686289) (lf 11879686289)) (node (lf 121510733439179) (lf 9371981933915436531796) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 936825693676208140) (lf 3277077) (lf 3277077))) (node (node (lf 12416393367) (lf 94561624227868) (lf 12416393367) (lf 12416393367)) (node (lf 1126002723126591642) (lf 8043744285419708792884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391821) (lf 5903651739295679725588) (lf 3391821) (lf 3391821))) (node (node (lf 88521357582479) (lf 1144030862041055260) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466154191170060422) (lf 102259816497210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1022435873407041568) (lf 16175194343) (lf 16175194343)) (node (lf 3408255) (lf 7674674279463350894614) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 119855827861532) (lf 792718200839471130) (lf 155659)) (node (lf 88521290481808) (lf 1144040757645852700) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564335817) (lf 8486466146488078221370) (lf 14564335817) (lf 14564335817)) (node (lf 958563) (lf 124809335062566) (lf 958563) (lf 958563))) (node (node (lf 1812062219) (lf 8926117942) (lf 990888686051000356) (lf 1812062219)) (node (lf 12550758563) (lf 8855401012569777553438) (lf 12550758563) (lf 12550758563)) (node (lf 9003002018649834406084) (lf 117655797940302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 666609714691473420) (lf 2089211) (lf 2089211))) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 1044939574134423612) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9371909854331165917228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712735) (lf 1135024762164019286) (lf 712735) (lf 712735)) (node (lf 3162407) (lf 5903633721598635327502) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868939) (lf 98964099989532) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325087) (lf 9372080995515052818484) (lf 12819325087) (lf 12819325087)) (node (lf 893003) (lf 1022418280415428628) (lf 893003) (lf 893003)) (node (lf 3473761) (lf 6789194534027151147028) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597587) (lf 810734803405406238) (lf 7969930273233320935450) (lf 1597587)) (node (lf 99517145063587) (lf 810734799445983262) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436465167) (lf 1135009369001230394) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 138003474743352) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 102263641718842) (lf 1044956070835716132) (lf 81000833945388945089052676)) (node (lf 1062944631225090188) (lf 9372080983420424912926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 1135033558256894030) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678910) (lf 7969687071156861091852) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 954862087250813060) (lf 139646433263623) (lf 990906280519008326) (lf 954862087250813060)) (node (lf 31339772698647) (lf 98961281433652) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973352481) (lf 139646433427556) (lf 5973352481) (lf 5973352481)) (node (lf 3473717) (lf 6789122473134578204686) (lf 3473717) (lf 3473717))) (node (node (lf 33537050976269) (lf 981886979388424220) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515681) (lf 126450682937398) (lf 1515681) (lf 1515681)) (node (lf 1958091) (lf 1022435872735952918) (lf 1958091) (lf 1958091)) (node (lf 3375473) (lf 1044916484390223892) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171591) (lf 86870479274014) (lf 7969786161343779700768) (lf 1171591)) (node (lf 1035920284480454790) (lf 7822257243650597011486) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728595) (lf 1135023662652096588) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 138003474792510) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 139646903238732) (lf 936845484885508144) (lf 1140973581)) (node (lf 1071961176328683662) (lf 963864884029079596) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 103972048106303450790821912) (lf 8486484175180238897236) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293449) (lf 747674507984289804) (lf 3293449) (lf 3293449))) (node (node (lf 1677910037) (lf 837756396002066460) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 963869282075787316) (lf 101716906541208) (lf 101716906541208)) (node (lf 131407277777095) (lf 1022408384273760268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309885) (lf 7969849201842958352398) (lf 3309885) (lf 3309885))) (node (node (lf 34636696870935) (lf 119852807864348) (lf 34636696870935) (lf 34636696870935)) (node (lf 109964384813188) (lf 1144034160575987766) (lf 109964384813188) (lf 109964384813188)) (node (lf 8389501005) (lf 138003474497562) (lf 8389501005) (lf 8389501005)) (node (lf 3506553) (lf 720658407778156566) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1384583) (lf 1135001673023848492) (lf 7305766425083811184672) (lf 1384583)) (node (lf 11879653541) (lf 963857187447881758) (lf 11879653541) (lf 11879653541)) (node (lf 48933972369477) (lf 126451891093580) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 1044959922079203408) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 139646903238734) (lf 882806686598266936) (lf 14026940557)) (node (lf 3959857203) (lf 1135001672419475500) (lf 3959857203) (lf 3959857203)) (node (lf 1126020867820241050) (lf 9372081013107238862932) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227927) (lf 7674701295563557027852) (lf 3227927) (lf 3227927))) (node (node (lf 14563877013) (lf 963864884028997660) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 9298122882434240004148) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 1022408384407977998) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539277) (lf 6051252713483388846100) (lf 3539277) (lf 3539277))) (node (node (lf 105014032031895) (lf 117655797940252) (lf 105014032031895) (lf 105014032031895)) (node (lf 5436416071) (lf 102262635069498) (lf 5436416071) (lf 5436416071)) (node (lf 2089199) (lf 1022413883442593828) (lf 2089199) (lf 2089199)) (node (lf 3539327) (lf 120956345876502) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726492) (lf 7010591495007622332442) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 138546787581980) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 9371909862027747311674) (lf 5302231115) (lf 5302231115)) (node (lf 974899) (lf 1022425978875985968) (lf 974899) (lf 974899))) (node (node (lf 13624254603) (lf 8926298166) (lf 7674674287159932289060) (lf 13624254603)) (node (lf 33538393350181) (lf 8486484145493424947230) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 1035947767908483150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065756268) (lf 7969660049559096819724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1220629) (lf 1135024762768031830) (lf 972891874627551292) (lf 1220629)) (node (lf 101716973740181) (lf 94566053871660) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619407) (lf 119854821310554) (lf 6107619407) (lf 6107619407)) (node (lf 3309863) (lf 7010438366023221690382) (lf 3309863) (lf 3309863))) (node (node (lf 981886983952621706) (lf 5100716060) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325151) (lf 1144016568389681206) (lf 17114325151) (lf 17114325151)) (node (lf 909355) (lf 1022431474555158548) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 828743699323617300) (lf 3391845) (lf 3391845)))) (node (node (node (lf 172037) (lf 86870344712222) (lf 6493992592248802672672) (lf 172037)) (node (lf 774711505958748292) (lf 810734802398773278) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62127843434573) (lf 117653516173388) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 124807857881148) (lf 2056371) (lf 2056371))) (node (node (lf 79174300680324) (lf 102263507845178) (lf 7674674288259443916838) (lf 79174300680324)) (node (lf 11879637135) (lf 810742496161595436) (lf 11879637135) (lf 11879637135)) (node (lf 972895731106496662) (lf 1144046255204073550) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17047716080) (lf 6789122472035066576908) (lf 17047716080) (lf 17047716080))) (node (node (lf 84023517438318590189256710) (lf 1144040757645852677) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 98964100005940) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 1144040757646000230) (lf 843875) (lf 843875)) (node (lf 3506487) (lf 7969714093854136991758) (lf 3506487) (lf 3506487))) (node (node (lf 1302559) (lf 1144016568389681180) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 139646433083446) (lf 4765294659) (lf 4765294659)) (node (lf 2056395) (lf 1022405086678351898) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 57349) (lf 1144001175831429150) (lf 7231952427191074488352) (lf 57349)) (node (lf 3825541159) (lf 837756400163045406) (lf 3825541159) (lf 3825541159)) (node (lf 6107619411) (lf 1080981565829988428) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 1022435875822960708) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214731789) (lf 117656804573262) (lf 7674701315354766327856) (lf 2214731789)) (node (lf 1369155862660448272) (lf 837764093791649836) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 977398781112287384) (lf 9371927890719907987540) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260685) (lf 7969786150348663422988) (lf 3260685) (lf 3260685))) (node (node (lf 2214797333) (lf 981871586225405980) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1080962874132250676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135805189808295) (lf 1022421578413490188) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 990906276760911886) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 8053702684) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 138546787418166) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 1022413883174158368) (lf 16980484269) (lf 16980484269)) (node (lf 3391869) (lf 7969714098252183502870) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384581) (lf 98964972617780) (lf 8560145022098342395936) (lf 1384581)) (node (lf 15637815465) (lf 1080950779504345118) (lf 15637815465) (lf 15637815465)) (node (lf 12544182333624451366932) (lf 138546787582028) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139654554501334) (lf 127558584336488) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1204243) (lf 116557158842452) (lf 1044936275599523896) (lf 1204243)) (node (lf 12550840499) (lf 1080958476085739564) (lf 12550840499) (lf 12550840499)) (node (lf 139103053766869) (lf 9371927891819419615318) (lf 139103053766869) (lf 139103053766869)) (node (lf 3391773) (lf 990899679556829196) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 94566053412892) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 981883682867068980) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 1022424877082640398) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 7010483405318030360596) (lf 3424597) (lf 3424597))) (node (node (lf 720663361889681550) (lf 1080983764853276700) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5973286981) (lf 963872580610670650) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992432) (lf 1022424878559035428) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 94567060045852) (lf 8560145016600784257046) (lf 94567060045852) (lf 94567060045852))))) (node (node (node (node (lf 1138823) (lf 9060679708) (lf 972862187813437466) (lf 1138823)) (node (lf 12013887651) (lf 774706000950558750) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 9371927876426256826426) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 138003474677808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624369291) (lf 8926462006) (lf 882795691481989156) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 86869472477214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973401671) (lf 1144034160575987790) (lf 5973401671) (lf 5973401671)) (node (lf 14020088513050675347516) (lf 5903633720499123699724) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980732527781374738436) (lf 119855693725786) (lf 127558113624124) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 1035922480349102124) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523538511) (lf 1144034160576233562) (lf 8523538511) (lf 8523538511)) (node (lf 3506477) (lf 8559964868217642598414) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236557) (lf 6711328796) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 131948912148534) (lf 17114325151) (lf 17114325151)) (node (lf 109412288176133264657432618) (lf 1022401787874983958) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539301) (lf 7969822183543728963604) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1220741) (lf 981871589111578654) (lf 6789149504627947126816) (lf 1220741)) (node (lf 1368103) (lf 86866653528094) (lf 1368103) (lf 1368103)) (node (lf 7583965261) (lf 8053702732) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056518695862450) (lf 124809065988156) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961376916589078724614) (lf 116557158711372) (lf 972868784883204134) (lf 9961376916589078724614)) (node (lf 12819193999) (lf 8486313016404165951532) (lf 12819193999) (lf 12819193999)) (node (lf 1108003719927611542) (lf 8043744303011894837332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3416479) (lf 7969714092754625363980) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 138547391594616) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279136297) (lf 8043618184630142189620) (lf 66524279136297) (lf 66524279136297)) (node (lf 57731139018789) (lf 1144052852273938552) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277113) (lf 828740400788733966) (lf 3277113) (lf 3277113))) (node (node (lf 2214846491) (lf 119852807847964) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1035945568885194806) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 1022413882771505178) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 5903651740395191353366) (lf 3506547) (lf 3506547)))) (node (node (node (lf 204817) (lf 837764097616855084) (lf 855771894291857440) (lf 204817)) (node (lf 7046766629) (lf 954849988058906654) (lf 7046766629) (lf 7046766629)) (node (lf 14295916739) (lf 1080983764853276748) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1022431477910601798) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 126452897726542) (lf 990899681972748336) (lf 5436088337)) (node (lf 1450153) (lf 8855274919476792344620) (lf 1450153) (lf 1450153)) (node (lf 119311240331416) (lf 1135023662652227668) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260687) (lf 7674674273965792755724) (lf 3260687) (lf 3260687))) (node (node (lf 5972959257) (lf 86869471903772) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 7896161325630509187124) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 1022435872064864268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 675621311992741908) (lf 3162439) (lf 3162439))) (node (node (lf 4228112399) (lf 981901273039798300) (lf 4228112399) (lf 4228112399)) (node (lf 127008023060679) (lf 131949449314358) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 1130507970812559392) (lf 7584211023) (lf 7584211023)) (node (lf 3506557) (lf 7674593214670058078230) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646737) (lf 1080962875541815348) (lf 7969930276531855818784) (lf 1646737)) (node (lf 3959775267) (lf 7896161313535881281566) (lf 3959775267) (lf 3959775267)) (node (lf 119311307530437) (lf 981901273039798350) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466033208) (lf 6493893502061884063756) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5570207763) (lf 116557159006292) (lf 990906279579484216) (lf 5570207763)) (node (lf 12550824083) (lf 8043735273822407524396) (lf 12550824083) (lf 12550824083)) (node (lf 16913244378) (lf 1135024762163855446) (lf 16913244378) (lf 16913244378)) (node (lf 3211553) (lf 8560226075896518934540) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 837768490630152220) (lf 50031738724379) (lf 50031738724379)) (node (lf 11658900734476825231388) (lf 98964100382772) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 131957033582792) (lf 124809334865934) (lf 131957033582792) (lf 131957033582792)) (node (lf 3391835) (lf 990879888884105236) (lf 3391835) (lf 3391835))) (node (node (lf 855771350710796430) (lf 126450683117596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047159881) (lf 1080966172667134010) (lf 7047159881) (lf 7047159881)) (node (lf 16175194321) (lf 1044959919126413348) (lf 16175194321) (lf 16175194321)) (node (lf 9060139036) (lf 6493974574551758274586) (lf 9060139036) (lf 9060139036)))))) (node (node (node (node (node (lf 155655) (lf 9060335644) (lf 990879889286758426) (lf 155655)) (node (lf 10625473221738958618640) (lf 1080990361923141660) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027399365) (lf 954865382295502906) (lf 14027399365) (lf 14027399365)) (node (lf 132506789224625) (lf 1022425978204897318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1138699) (lf 1144013269854748679) (lf 6789194542823244169252) (lf 1138699)) (node (lf 1400995) (lf 9371900839435329765406) (lf 1400995) (lf 1400995)) (node (lf 119311307415701) (lf 117654455763022) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 981902375437156438) (lf 936853181466918972) (lf 14161191059)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 745503) (lf 1080981566367072342) (lf 745503) (lf 745503)) (node (lf 3227941) (lf 7674512145478718750734) (lf 3227941) (lf 3227941))) (node (node (lf 120407194820747) (lf 98962757812252) (lf 120407194820747) (lf 120407194820747)) (node (lf 69823216672799) (lf 1080962874669400116) (lf 69823216672799) (lf 69823216672799)) (node (lf 131957033337000) (lf 1022407285298987028) (lf 131957033337000) (lf 131957033337000)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 139647037456412) (lf 990899680496353306) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 774706005379743774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 9371981919621785370682) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 1022431476971077688) (lf 2007219) (lf 2007219))) (node (node (lf 42334217707533) (lf 102263507484730) (lf 7674701308757696561188) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 9298239963929923944478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 139646433263694) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 6493947545257412608012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810731505810817156) (lf 126452897726564) (lf 8560226103384309628990) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1144008871808794668) (lf 31339772796967) (lf 31339772796967)) (node (lf 729169) (lf 1135039055815114852) (lf 729169) (lf 729169)) (node (lf 3309873) (lf 990876589946519566) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 102259682131996) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564833) (lf 117653516173366) (lf 1564833) (lf 1564833)) (node (lf 1941675) (lf 1022424877619511318) (lf 1941675) (lf 1941675)) (node (lf 3457387) (lf 936830091722719252) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 1080950780913909790) (lf 7010555469509138186272) (lf 188423)) (node (lf 11342766243) (lf 1144001175226859550) (lf 11342766243) (lf 11342766243)) (node (lf 16107839632) (lf 1035944469373550668) (lf 16107839632) (lf 16107839632)) (node (lf 8121131061) (lf 1022424880303865918) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671480971) (lf 8926462028) (lf 8560118009296671146032) (lf 10671480971)) (node (lf 1071953479747289230) (lf 837764092583657516) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8120901717) (lf 9298122900026426048596) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 7674584201973245181964) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664902) (lf 774706000279355420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308765289616048152) (lf 98961281613876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 108203214782563847118798918) (lf 1022401787203895308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 120955809005582) (lf 3473723) (lf 3473723))) (node (node (lf 2214846479) (lf 138546787221532) (lf 2214846479) (lf 2214846479)) (node (lf 55531042054213) (lf 1080983764853276726) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501029) (lf 1022431474957811738) (lf 8389501029) (lf 8389501029)) (node (lf 3424633) (lf 990876590483390486) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926286892) (lf 120957016965152) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1134993975838081054) (lf 11879653543) (lf 11879653543)) (node (lf 14698569923) (lf 138546787418188) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 1022435876628267088) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 138547391594574) (lf 8560226095687728234544) (lf 14026940559)) (node (lf 16174686381) (lf 954857684640301100) (lf 16174686381) (lf 16174686381)) (node (lf 121510733439131) (lf 1080980466855444564) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293461) (lf 972854491232043020) (lf 3293461) (lf 3293461))) (node (node (lf 14563877015) (lf 837764092583575580) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 8486466143189543338036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642343) (lf 1022401787338113038) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440973) (lf 693635710502256660) (lf 3440973) (lf 3440973))) (node (node (lf 105014166282391) (lf 981902372551442460) (lf 105014166282391) (lf 105014166282391)) (node (lf 1035945575462789254) (lf 954865381221695546) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974511) (lf 124809335013408) (lf 1974511) (lf 1974511)) (node (lf 3441023) (lf 855766396733718550) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 6711115781) (lf 7674638252865355120666) (lf 286731)) (node (lf 1335331) (lf 131949449314332) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 8855401027962940342330) (lf 15638077641) (lf 15638077641)) (node (lf 958547) (lf 1044959919260631078) (lf 958547) (lf 958547))) (node (node (lf 9597722763) (lf 5234933767) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 12550758539) (lf 963857189729648670) (lf 12550758539) (lf 12550758539)) (node (lf 8117540287063797563540) (lf 1135024762163740750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056411) (lf 7010429357724455305228) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 1080981567373705302) (lf 936856480001851452) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 9371927868729675431980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1040463) (lf 1144031961552978006) (lf 1040463) (lf 1040463)) (node (lf 3211559) (lf 6493929531958414721038) (lf 3211559) (lf 3211559))) (node (node (lf 837756402512576650) (lf 1135006070465789980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 102259816349750) (lf 17114325179) (lf 17114325179)) (node (lf 892971) (lf 124804502355988) (lf 892971) (lf 892971)) (node (lf 3490145) (lf 792714902304587796) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 86870478733342) (lf 990906277566218266) (lf 1597603)) (node (lf 99517413499043) (lf 810734799580200990) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302181903) (lf 1144016568390189114) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 1044959920468590648) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098436) (lf 954865384510095418) (lf 6789194543922755797030) (lf 81000834017453136398098436)) (node (lf 1062946280693858444) (lf 810742494550982700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118211661586583) (lf 1144040757645852750) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089213) (lf 990876589812301836) (lf 2089213) (lf 2089213))) (node (node (lf 1237015) (lf 139647037456484) (lf 990910679236673616) (lf 1237015)) (node (lf 34638307581975) (lf 963869282075590708) (lf 34638307581975) (lf 34638307581975)) (node (lf 193519952724000) (lf 1144052852273938532) (lf 193519952724000) (lf 193519952724000)) (node (lf 3522869) (lf 720654009731645454) (lf 3522869) (lf 3522869))) (node (node (lf 10477894764999764770828) (lf 1080966172666970140) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1450145) (lf 131948912164918) (lf 1450145) (lf 1450145)) (node (lf 1958059) (lf 124809334931478) (lf 1958059) (lf 1958059)) (node (lf 3408241) (lf 7674701299961603538964) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 1134993976442454046) (lf 990888685782564896) (lf 1237127)) (node (lf 1384489) (lf 837756398820868126) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 1144030862041055308) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 1044959920871243838) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731791) (lf 139646433067015) (lf 972874282441343024) (lf 2214731791)) (node (lf 1450033) (lf 94566053494828) (lf 1450033) (lf 1450033)) (node (lf 119311441764553) (lf 8855419056655101018196) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 7674593209172499939340) (lf 3326217) (lf 3326217))) (node (node (lf 2214797335) (lf 86866519113756) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 981883680853704756) (lf 1531963) (lf 1531963)) (node (lf 135805324288199) (lf 1022413881831981068) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162431) (lf 990896381156114446) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 6711525404) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 126450683117622) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973)) (node (lf 3187075) (lf 7010483406417541988374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 1144008872278605868) (lf 7674701306558673305632) (lf 1646727)) (node (lf 12416524453) (lf 981871586225799198) (lf 12416524453) (lf 12416524453)) (node (lf 48933972369429) (lf 1144040757645852748) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 120960775381080) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 139646433083399) (lf 936849882932019256) (lf 14027071633)) (node (lf 3557187619) (lf 1144008871808434220) (lf 3557187619) (lf 3557187619)) (node (lf 1126020867820175514) (lf 8855419057754612645974) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277079) (lf 7969849200743446724620) (lf 3277079) (lf 3277079))) (node (node (lf 12416458905) (lf 981879282806915100) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 9371909858729212428340) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227497) (lf 1022413881966198798) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162451) (lf 6493974571253223391252) (lf 3162451) (lf 3162451))) (node (node (lf 105014032031887) (lf 1135024762163740700) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286983) (lf 1135009369000869946) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 1022418281489170468) (lf 1974385) (lf 1974385)) (node (lf 86870344319004) (lf 1044917583901851670) (lf 86870344319004) (lf 86870344319004))))) (node (node (node (node (lf 1138821) (lf 131950321729564) (lf 990893083426488346) (lf 1138821)) (node (lf 12013838499) (lf 139646433427484) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 8855419042361449857082) (lf 6107537483) (lf 6107537483)) (node (lf 811091) (lf 1022431476434206768) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 126452763508790) (lf 7969822192339821985828) (lf 10403045515)) (node (lf 26941055082509) (lf 8855419026968287068190) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 1080983764853276750) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14020088513050675347516) (lf 990873291277369356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29139004497941) (lf 1135024762902249558) (lf 120960238354492) (lf 29139004497941)) (node (lf 99517816152213) (lf 1135001672419672108) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619359) (lf 1144034160576069722) (lf 6107619359) (lf 6107619359)) (node (lf 3391789) (lf 7674521152677973508110) (lf 3391789) (lf 3391789))) (node (node (lf 981886983751221386) (lf 5234933788) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325087) (lf 5235114038) (lf 12819325087) (lf 12819325087)) (node (lf 811083) (lf 124809334915092) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 7010591491709087449108) (lf 3424613) (lf 3424613)))) (node (node (node (lf 303109) (lf 86870478929950) (lf 6789140497428692369440) (lf 303109)) (node (lf 810740302977712260) (lf 9297969747952281223198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436465225) (lf 6711525452) (lf 5436465225) (lf 5436465225)) (node (lf 1859795) (lf 124808529051708) (lf 1859795) (lf 1859795))) (node (node (lf 94567463469188) (lf 1135009369605242938) (lf 8560118003799113007142) (lf 94567463469188)) (node (lf 12819243151) (lf 7822230229749414133804) (lf 12819243151) (lf 12819243151)) (node (lf 1108004270019068054) (lf 138546787582030) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 720652910220017676) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 1135039056419192944) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1144013269854765108) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892579) (lf 9372081023002843512934) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 990879888481452046) (lf 3178809) (lf 3178809))) (node (node (lf 18144022454295) (lf 5235114012) (lf 18144022454295) (lf 18144022454295)) (node (lf 5570601027) (lf 981901273039798326) (lf 5570601027) (lf 5570601027)) (node (lf 2056363) (lf 1130491477735243802) (lf 2056363) (lf 2056363)) (node (lf 3359091) (lf 990906277163565076) (lf 3359091) (lf 3359091)))) (node (node (node (lf 139271) (lf 810742499852582956) (lf 7305739403486046912544) (lf 139271)) (node (lf 7046766631) (lf 9297996769550045495326) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 117655797940300) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549813) (lf 124809335308356) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288473613) (lf 119855693643854) (lf 7969849220534656024624) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 837764093925867564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311374647448) (lf 1035944469373681748) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293453) (lf 990888684440387596) (lf 3293453) (lf 3293453))) (node (node (lf 3825410069) (lf 86868129726492) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 98964100202548) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870068535266394310) (lf 1022424876948422668) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 8560226076996030562318) (lf 3178821) (lf 3178821))) (node (node (lf 34636696838159) (lf 138546787237916) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 139646433263670) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1022418281220735008) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 990879889018322966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 98965106835508) (lf 7674728328156437577760) (lf 1646725)) (node (lf 15637881001) (lf 86869472296990) (lf 15637881001) (lf 15637881001)) (node (lf 12544308436063486623764) (lf 139646433427532) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66527500640313) (lf 5460875833932270125068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 1035944471454072916) (lf 7674701319752812838968) (lf 1543675923)) (node (lf 12148170915) (lf 94566053691436) (lf 12148170915) (lf 12148170915)) (node (lf 138553297944788) (lf 1035945568885309526) (lf 138553297944788) (lf 138553297944788)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077))) (node (node (lf 32437673631771) (lf 1135001672419213340) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 9371927873127721943092) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 1022425976594284558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 7231844334202947633172) (lf 3490133) (lf 3490133))) (node (node (lf 855771900802187414) (lf 119854821228572) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7047028805) (lf 981886979388588090) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510795824) (lf 1022431475628900388) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 98964972404764) (lf 7674737329858134196246) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 1204359) (lf 138547525812252) (lf 120956614311962) (lf 1204359)) (node (lf 8338730055520019054755) (lf 6862963501421172195358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 1080966172667314234) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 1044959919931719728) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 138547391594550) (lf 936838887815741476) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 1134993975838277662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973401623) (lf 126450683117646) (lf 5973401623) (lf 5973401623)) (node (lf 16980549853) (lf 675616913946230796) (lf 16980549853) (lf 16980549853))) (node (node (lf 83418980840614172431630340) (lf 1080983766262743130) (lf 7674728344649111994430) (lf 83418980840614172431630340)) (node (lf 1098979476296319124) (lf 9371981911925203976236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5839118367) (lf 9372081016405773746266) (lf 5839118367) (lf 5839118367)) (node (lf 3178801) (lf 5903651735997144842254) (lf 3178801) (lf 3178801))) (node (node (lf 33537319477275) (lf 131948911968284) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819308721) (lf 8053686326) (lf 12819308721) (lf 12819308721)) (node (lf 1958125) (lf 1022405086409916438) (lf 1958125) (lf 1958125)) (node (lf 3359079) (lf 990893083023835156) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1351813) (lf 981871589245796382) (lf 747685503100567584) (lf 1351813)) (node (lf 10846928731713944436742) (lf 954849988058726430) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7583965257) (lf 138546787237964) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 14764761148) (lf 2007157) (lf 2007157))) (node (node (lf 81605370651179753903570950) (lf 119855693643852) (lf 7674701309857208188966) (lf 81605370651179753903570950)) (node (lf 12819161231) (lf 8855247897879028072492) (lf 12819161231) (lf 12819161231)) (node (lf 1777753) (lf 963886875201421396) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 990879888347234316) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532435) (lf 138547525812344) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136281) (lf 8855274923874838855732) (lf 66524279136281) (lf 66524279136281)) (node (lf 107598678076773038304280644) (lf 124807724097604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 7674674275065304383502) (lf 3309881) (lf 3309881))) (node (node (lf 18144022421519) (lf 6711509020) (lf 18144022421519) (lf 18144022421519)) (node (lf 8338874188302428700867) (lf 1080981565829988406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194661) (lf 1022418280818081818) (lf 7584194661) (lf 7584194661)) (node (lf 3539315) (lf 6493947550754970746902) (lf 3539315) (lf 3539315)))) (node (node (node (lf 335889) (lf 94566926090284) (lf 882793492458733600) (lf 335889)) (node (lf 3825606697) (lf 963857187447865374) (lf 3825606697) (lf 3825606697)) (node (lf 14295916691) (lf 1144034160575987788) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1022435875957178438) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 131950321729614) (lf 8560172052492199690288) (lf 5436219409)) (node (lf 1450129) (lf 837764096744439852) (lf 1450129) (lf 1450129)) (node (lf 1794139) (lf 1144030862041186388) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 990893082486964236) (lf 3178773) (lf 3178773))) (node (node (lf 5973155865) (lf 1134993975837704220) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078634) (lf 8043735278220454035508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908841) (lf 124809334849548) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 7674521155976508391444) (lf 3260743) (lf 3260743))) (node (node (lf 88521357615255) (lf 116554944118812) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 1144046255204073526) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 1022424878290599968) (lf 8523735143) (lf 8523735143)) (node (lf 3539325) (lf 792716001816215574) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384601) (lf 98964972961844) (lf 990906277968871456) (lf 1384601)) (node (lf 1417387) (lf 8043735266125826129950) (lf 1417387) (lf 1417387)) (node (lf 119311307530389) (lf 1080980466318344270) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643491687329514818043960) (lf 7674485122781442850828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1812127763) (lf 116556286296071) (lf 8560226100085774745656) (lf 1812127763)) (node (lf 837768498751226002) (lf 954857685714108460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16913244372) (lf 1144031961552814166) (lf 16913244372) (lf 16913244372)) (node (lf 3244321) (lf 990910674673270796) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 98961147199516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 1144013269855141940) (lf 1564735) (lf 1564735)) (node (lf 131957033582760) (lf 1044959917650018318) (lf 131957033582760) (lf 131957033582760)) (node (lf 3440987) (lf 8560009907512451268628) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 131948912345116) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 102262635085882) (lf 13490512069) (lf 13490512069)) (node (lf 16175177961) (lf 1022413883576811558) (lf 16175177961) (lf 16175177961)) (node (lf 102263507337244) (lf 720660606801412122) (lf 102263507337244) (lf 102263507337244)))))) (node (node (node (node (node (lf 286727) (lf 116557158711324) (lf 738675005310926874) (lf 286727)) (node (lf 10805829785) (lf 126451891093532) (lf 10805829785) (lf 10805829785)) (node (lf 14564270277) (lf 9371900854828492554298) (lf 14564270277) (lf 14564270277)) (node (lf 16174948529) (lf 936839988602601510) (lf 16174948529) (lf 16174948529))) (node (node (lf 1006739467) (lf 1144013270459334708) (lf 792723698397610020) (lf 1006739467)) (node (lf 1532075) (lf 8043744273325080887326) (lf 1532075) (lf 1532075)) (node (lf 134704738771093) (lf 1035945568885194830) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007675) (lf 6493920523659648335884) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 117656804687958) (lf 972881979022753852) (lf 10403111059)) (node (lf 33538661720085) (lf 963864886311043116) (lf 33538661720085) (lf 33538661720085)) (node (lf 712783) (lf 9298239994716249522262) (lf 712783) (lf 712783)) (node (lf 3260709) (lf 990873291411587086) (lf 3260709) (lf 3260709))) (node (node (lf 120409073901723) (lf 1035926877187244060) (lf 120409073901723) (lf 120409073901723)) (node (lf 1432213954964668446) (lf 9372026952319524274228) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 909421) (lf 1022408384810631188) (lf 909421) (lf 909421)) (node (lf 3408225) (lf 7969732111551181389844) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 774706006252159006) (lf 990900780007997466) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9297933719155262193694) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436465223) (lf 9298239979323086733370) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 1022435875017654328) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 102263507501114) (lf 7969849213937586257956) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 9372026940224896368670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804250415303) (lf 1080990361923141710) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783983) (lf 693631312455745548) (lf 17114783983) (lf 17114783983))) (node (node (lf 954846693886673028) (lf 8926462052) (lf 990910678028714046) (lf 954846693886673028)) (node (lf 34638441930791) (lf 9372080991117006307372) (lf 34638441930791) (lf 34638441930791)) (node (lf 729121) (lf 1144046255204073572) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 8559982882616152113166) (lf 3391797) (lf 3391797))) (node (node (lf 33537319477269) (lf 102259816349724) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416589985) (lf 119852807864374) (lf 12416589985) (lf 12416589985)) (node (lf 1958115) (lf 1022425977131155478) (lf 1958115) (lf 1958115)) (node (lf 3539307) (lf 972858889278554132) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 1080950781048127518) (lf 7231916398394055458848) (lf 319495)) (node (lf 15503532199) (lf 837756397210255390) (lf 15503532199) (lf 15503532199)) (node (lf 131955422724240) (lf 1080980466318344268) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566565) (lf 1022431477373730878) (lf 8389566565) (lf 8389566565))) (node (node (lf 711647915559436422) (lf 138546787221509) (lf 855780690384879664) (lf 711647915559436422)) (node (lf 1071961176731369614) (lf 94563100704812) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 66526426865737) (lf 9371909876321398472788) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7969732107153134878732) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 810734797835190300) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622761) (lf 1080962874132234292) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798886) (lf 1022405085738827788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 1044913185855340558) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 139646433067036) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 119854821228598) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 1022435873004388378) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 6493974572352735019030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 1080958477629521964) (lf 1044923081459990560) (lf 1187975)) (node (lf 12416524455) (lf 1144001175227039774) (lf 12416524455) (lf 12416524455)) (node (lf 14698569875) (lf 139646433263692) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 124809335406672) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 138546787237895) (lf 1044956071641022512) (lf 10805715085)) (node (lf 1466419) (lf 1080958476085723180) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 9372026969911710318676) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 120955674787852) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 94563100622876) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 8855401024664405458996) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243881) (lf 1022405085873045518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 7674539170375017906196) (lf 3457357) (lf 3457357))) (node (node (lf 105014166282383) (lf 1035945568885194780) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 963872580610654266) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 138003474546720) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 936831191234347030) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 8926298140) (lf 990888685379911706) (lf 548875)) (node (lf 2617548835) (lf 1135039055815114780) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 963872582892437562) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 124806381404208) (lf 974947) (lf 974947))) (node (node (lf 10403029131) (lf 9060335670) (lf 7010591500505180471332) (lf 10403029131)) (node (lf 1417261) (lf 9298122870339612098590) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1144031961552699470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056379) (lf 7231790286609372577804) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 117656670634070) (lf 1044942872669356092) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1035922479141126188) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 647199) (lf 9372081014206750490710) (lf 647199) (lf 647199)) (node (lf 3227943) (lf 6789077437138304417806) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 1144013269854748700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564831) (lf 102262634922038) (lf 1564831) (lf 1564831)) (node (lf 909411) (lf 1022424877485293588) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 837756401169678366) (lf 8560226083593100328986) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 7822230222052832739358) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 9372080998813587701818) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 124807320944700) (lf 2056419) (lf 2056419))) (node (node (lf 95117487743115) (lf 102263507681338) (lf 8560081975002093977638) (lf 95117487743115)) (node (lf 11879669903) (lf 6862999537914772619308) (lf 11879669903) (lf 11879669903)) (node (lf 135804116066455) (lf 131949449314382) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089201) (lf 6051252709085342334988) (lf 2089201) (lf 2089201))) (node (node (lf 47832447049751) (lf 1080990361923141637) (lf 1044956073788506192) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 981883680853508148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859683) (lf 9298240003512342544486) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 7010483402019495477262) (lf 3408183) (lf 3408183))) (node (node (lf 10478020867438799962132) (lf 102262634922012) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104465954111648) (lf 8053702710) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859787) (lf 138003474464790) (lf 1859787) (lf 1859787)) (node (lf 3441009) (lf 990896381558767636) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 1134993976576671774) (lf 8560081971703559094304) (lf 1368199)) (node (lf 2751782949) (lf 8486340030305348829214) (lf 2751782949) (lf 2751782949)) (node (lf 6107603027) (lf 981902372551442508) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 1022425980218163268) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473615) (lf 139647037456460) (lf 120958090706992) (lf 3288473615)) (node (lf 1369121227708629008) (lf 1135001672419295276) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 119311441764505) (lf 981901275053113428) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195149) (lf 792710504258076684) (lf 3195149) (lf 3195149))) (node (node (lf 3825410071) (lf 86866653331484) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 98962758025268) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805324288167) (lf 1022418279878557708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244351) (lf 8560145012202737745934) (lf 3244351) (lf 3244351))) (node (node (lf 34636696870927) (lf 126450682937372) (lf 34636696870927) (lf 34636696870927)) (node (lf 116561454579844) (lf 131948912345142) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315497005) (lf 1022407286104293408) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 7231844335302459260950) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187973) (lf 1144008872412823596) (lf 7969849211738563002400) (lf 1187973)) (node (lf 15637749925) (lf 86868130119710) (lf 15637749925) (lf 15637749925)) (node (lf 48933972254741) (lf 1135039055815114828) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 124809335472216) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 139647037456462) (lf 972878680487854136) (lf 14027202705)) (node (lf 3557187603) (lf 963864884029276204) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 981902374564741206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 990896381021896716) (lf 3293463) (lf 3293463))) (node (node (lf 14563942553) (lf 1035922479140667420) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 981883681524891700) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500738633) (lf 1022418280012775438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 6789122476433113088020) (lf 3375445) (lf 3375445))) (node (node (lf 105014031999119) (lf 1144031961552699420) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028807) (lf 1144016568389828666) (lf 7047028807) (lf 7047028807)) (node (lf 62129454063665) (lf 124805576097828) (lf 62129454063665) (lf 62129454063665)) (node (lf 86870478536732) (lf 7674701301061115166742) (lf 86870478536732) (lf 86870478536732))))) (node (node (node (node (lf 1204357) (lf 131950455947292) (lf 855768595756974106) (lf 1204357)) (node (lf 11476983971) (lf 1144052852273938460) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 981886981401952314) (lf 14698504387) (lf 14698504387)) (node (lf 811059) (lf 1022435874480783408) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 131950321729590) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 33538393350157) (lf 9371927861033094037534) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 119854821228622) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 8559955859918876213260) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 46732801187861) (lf 1144031962022789206) (lf 1044949469739221052) (lf 46732801187861)) (node (lf 101716973625493) (lf 1144008871808630828) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523571279) (lf 9372026973210245202010) (lf 8523571279) (lf 8523571279)) (node (lf 3440941) (lf 7969669057857863204878) (lf 3440941) (lf 3440941))) (node (node (lf 8043618172539877081226) (lf 117653515976732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 116553870311478) (lf 17114325179) (lf 17114325179)) (node (lf 811051) (lf 138003474448404) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 7231952420594004721684) (lf 3457381) (lf 3457381)))) (node (node (node (lf 565253) (lf 954849991347306526) (lf 738678303845810208) (lf 565253)) (node (lf 810742502000967812) (lf 9371756724247253647390) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7583965263) (lf 126450682937420) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 138002668585020) (lf 1859763) (lf 1859763))) (node (node (lf 94567664820356) (lf 1135009369739460666) (lf 855775192826740774) (lf 94567664820356)) (node (lf 16040468623) (lf 7896017206044386557996) (lf 16040468623) (lf 16040468623)) (node (lf 9076770979996205891734) (lf 139646433427534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 7010483400919983849484) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279848181766) (lf 1144046255673950320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813337) (lf 837768491972378676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1859779) (lf 1144046255204139120) (lf 1859779) (lf 1859779)) (node (lf 3211577) (lf 8560009904213916385294) (lf 3211577) (lf 3211577))) (node (node (lf 18144022454287) (lf 116553870311452) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 116554944118838) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 1022407285701640218) (lf 1663147) (lf 1663147)) (node (lf 3391859) (lf 990910675210141716) (lf 3391859) (lf 3391859)))) (node (node (node (lf 204807) (lf 810742494416699399) (lf 7674674284960909033504) (lf 204807)) (node (lf 3288670245) (lf 9371783745845017919518) (lf 3288670245) (lf 3288670245)) (node (lf 14430150867) (lf 1135024762163740748) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 138003474841668) (lf 16443416757) (lf 16443416757))) (node (node (lf 5435957261) (lf 8926298190) (lf 8560145030894435418160) (lf 5435957261)) (node (lf 1450157) (lf 7896044227642150830124) (lf 1450157) (lf 1450157)) (node (lf 977398781112287384) (lf 1080980466318475348) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162383) (lf 828739301277106188) (lf 3162383) (lf 3162383))) (node (node (lf 5972893717) (lf 1035914782559158300) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1135006070466002996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394278) (lf 1022425976460066828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 5903633724897170210836) (lf 3293509) (lf 3293509))) (node (node (lf 2080563215) (lf 139646433083420) (lf 2080563215) (lf 2080563215)) (node (lf 98530627489893313900199942) (lf 126451891093558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 124805307662368) (lf 7584211047) (lf 7584211047)) (node (lf 3441021) (lf 8560009908611962896406) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253521) (lf 954862085975212084) (lf 8560172043696106668064) (lf 1253521)) (node (lf 8560118009301034123428) (lf 1134993975838097438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308436063486509076) (lf 1144052852273938508) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 5534662810227242549260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 1080980467727859796) (lf 7969849224932702535736) (lf 1812111379)) (node (lf 12148170899) (lf 1135001672419491884) (lf 12148170899) (lf 12148170899)) (node (lf 14832845012) (lf 1080981565830103126) (lf 14832845012) (lf 14832845012)) (node (lf 3522845) (lf 7969930265536739541004) (lf 3522845) (lf 3522845))) (node (node (lf 50029859676187) (lf 1144008871808172060) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810909) (lf 1035926877187637300) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789404873) (lf 1022431474152505358) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277145) (lf 7674566191972782178324) (lf 3277145) (lf 3277145))) (node (node (lf 855771900802187406) (lf 1135026961187029020) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5973352521) (lf 102261292908602) (lf 5973352521) (lf 5973352521)) (node (lf 13577312604388730732592) (lf 1022435873675477028) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 98959536390151) (lf 990906277297782806) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 1335431) (lf 139646432673797) (lf 1044919782925107226) (lf 1335431)) (node (lf 1351717) (lf 774706002426953758) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 102262635266106) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056437) (lf 124806918275128) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 138547525812278) (lf 972867685371576356) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 1144001175227236382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 131948912345166) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484317) (lf 7674521151578461880332) (lf 16980484317) (lf 16980484317))) (node (node (lf 83418980840616371656237060) (lf 119855693889626) (lf 7969876249829001691198) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 9298239971626505338924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523538463) (lf 126451891093604) (lf 8523538463) (lf 8523538463)) (node (lf 3211569) (lf 6493947546356924235790) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 8053506076) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308705) (lf 138546787221558) (lf 12819308705) (lf 12819308705)) (node (lf 1941731) (lf 1022413882503069718) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 8560117993903508357140) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1613957) (lf 86870344892446) (lf 8560036935707285307424) (lf 1613957)) (node (lf 10847144904496058220550) (lf 86868129923102) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16107839688) (lf 139646433083468) (lf 16107839688) (lf 16107839688)) (node (lf 8389599349) (lf 15235514428) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593089371192508422) (lf 119852807847943) (lf 990910676418101286) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 810742498980167724) (lf 16040386703) (lf 16040386703)) (node (lf 5973401685) (lf 8486466160781729382484) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 8560009903114404757516) (lf 3514795) (lf 3514795))) (node (node (lf 711652314142883974) (lf 139646903238776) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 66524279119897) (lf 837768494790950964) (lf 66524279119897) (lf 66524279119897)) (node (lf 107598678076773038304280612) (lf 1022395190134030348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 855761998687207438) (lf 3359035) (lf 3359035))) (node (node (lf 34636831121431) (lf 126450682920988) (lf 34636831121431) (lf 34636831121431)) (node (lf 1613893) (lf 117655797940278) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 124804905009178) (lf 8389533805) (lf 8389533805)) (node (lf 3252619) (lf 693636810013884438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598033) (lf 94567060308012) (lf 891800691847692320) (lf 598033)) (node (lf 7046832169) (lf 86868130103326) (lf 7046832169) (lf 7046832169)) (node (lf 14698602707) (lf 126450683117644) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 124809335324742) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 131950455947342) (lf 7674737344151785357360) (lf 9731956877)) (node (lf 1974449) (lf 9297996777246626889772) (lf 1974449) (lf 1974449)) (node (lf 6107586587) (lf 8855473099850629562452) (lf 6107586587) (lf 6107586587)) (node (lf 3195157) (lf 855760899175579660) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 1144001175226662940) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 8855392017465150701620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129454243941) (lf 1044959917515800588) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511))) (node (node (lf 88521357615247) (lf 1080980466318344220) (lf 88521357615247) (lf 88521357615247)) (node (lf 963880284776317062) (lf 139646433427510) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927759) (lf 1022425977802244128) (lf 7449927759) (lf 7449927759)) (node (lf 3359103) (lf 7674638250666331865110) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646745) (lf 1135006071070359604) (lf 8560226086891635212320) (lf 1646745)) (node (lf 11611234467) (lf 954849989132714014) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237829) (lf 1135023662652096590) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872496542763149099064) (lf 990869992742436876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10134659219) (lf 1135023663256404052) (lf 990910677626060856) (lf 10134659219)) (node (lf 1482805) (lf 8855392013067104190508) (lf 1482805) (lf 1482805)) (node (lf 745559) (lf 8855473100950141190230) (lf 745559) (lf 745559)) (node (lf 3277089) (lf 1044956069225103372) (lf 3277089) (lf 3277089))) (node (node (lf 102815008776339) (lf 98961281417244) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148511) (lf 8855473082258443518004) (lf 34638576148511) (lf 34638576148511)) (node (lf 1080992019110232232) (lf 1022399588717477908) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473755) (lf 6493992585651732906004) (lf 3473755) (lf 3473755))) (node (node (lf 2214846493) (lf 8053882908) (lf 2214846493) (lf 2214846493)) (node (lf 14027399367) (lf 1135009369000886330) (lf 14027399367) (lf 14027399367)) (node (lf 16175177937) (lf 1022418281623388198) (lf 16175177937) (lf 16175177937)) (node (lf 102263641554972) (lf 7010483408616565243930) (lf 102263641554972) (lf 102263641554972)))))))
set_option maxRecDepth 524288 in
private def p28871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c8e651fb8a6a47ea8edc27d23b5463e027918ea26f1a2489b518980a246228d6c281235946ee02691baa27b1a3489e51858d1a46128c1c68f230545ee131917aa2e300ec8b8516f84d245ba8bac03b22e9458e13a91628497013c12543e380a20f8a1f0c05107c10f7e02883de87cb01441f246ab8d161aaa119c03d046513b634684ec89d71a3427543658d1e0d92278c68d09e113a634684e889df1a34277457d8d1a15f205ac039016902ce01c80b2843b14e410e43bd8a6e0ef2094c03b0251049e01d8126824b00ec092455b8a6a156a0a0c04d0281050e0268142828f01340a34145809a0512063c04b018d02de01c80b6827f013409f412b807604aa2acc5350ab1155e29a85568aab14d42aa4231807a08c211cc03d047108d601e8234846f00f411b43cb807e0f2a1e7c03f079d0f3601f83cc87a300fc1e8435d8d1e0d721afc68f06bd0d86347836086c71a3c1b151478d02451a350c6890d41489e0259226a4431a04910401f807a007a8ffc5d123fd472e34691caa2f300fc8bc4097812e16e2916c3e30a6e0eec31d522b9d363d5c0cf8fba88c31184231802e813b16c42d7809d235148a62ee8546a44f0394912c097018d488e025804f0589488634286871831487e02884b2a43b14c42998d20a43714342848c8ca43314342818c98a42f3bbc7d781a520e1485620084070779484e0cc81a51d59007e035801f0469484678e8e79033e3c02907d0051faa072479a520d803600740c7469b8d021a6a905d1390f21482632385c50d2b1a0434a47198f661c6234bc6810d2d481e885853b2205481639f8eb5033e3ff239fc199034a3a9a34dc69b0e7d128e251863aa4070bf431d520186121e5e3cb87b30e5547fe01c803d23fb0b6413e82a6a3db08846f740ad80ca47b405651fb8bc6155a8fcc7b30f2d47de2ee85448d8f1efc3638064a3eb1e543e387d6a3e7058c04151f1895207e2373c7cd0dcd1ede3ea87b70c351b7e3e786dea3df2b0c1b58ae0a3db1b3c36251eb81ea04ca8f3c68b23ce47a627f85010a06323a8f3c68d0d1647968f28cf30a0e326a8f2c5090a1a320a8f1c165027d1cc63e387308f731f1c3dc861a8e4f1f5439346d78f9a1b5a367c7cf0d9d478607680828edf1dbc23a51df80960b2a382c7bf0e094776494892d0105064e07280828323064c0118190a3b70b6424ac5e5058d123624686230929474634684ed09d616ac8e8427b84f209ec11146198d0e05ec30c47478ea61d1a8ecc2d70585475e16b82c68f431ecc3d051998d0e0e048cc51d58d0e0bc41bf835096672ccc59f51d3a27e1f428e8c62b0d55473e8d485b88a9314cc2a451cd81c6031a8e5c5af0c6a13ba8e4c3d50a89471e2e780a722ad44d62048082a2671a3c8998363226a0be417d91b48dff1bfc364c6c900c944ce34785b705160a3489947398f7e1ce239ec7850e791e963d2859aa363179416147d38d1e18e417c82fb236213c235dc6bb0fa5471621985f4a3871a3c143838906c1470614385b8a37f189431c848ea37b1a3c14383970bd60d7431686aa8ef31f843bc514b80f601fc105478d8d1e452a35fc6bf0f19462e032918b068946ee0838146a3731a8c35944d58ca6123a268c4d100fe13528dbc45b08ba00ba8d3c68f07321aaa8c8c68f234d12e63479190896712e431584b28d271a0c34987df0d4b1a0c33185dd0d491e8e13985808d831b043d1859a8ef71f543bd51b5883246c28d9c09b031246c620b802ea35f00ac0c751ad8ba60a928d5c79f0fc946a629b8539005d469e1c583648ecf1ecc3b351a58b8610cc20980a70841468e3e987d50f59468689c87aaa33f17648cec6830d49466e14382c6a323061c89e4b3387022cca3efd1910fbd1e7e3e3879e8a930f542a4519985e20d428cbc5bf232b1a04349457d88b215f28c9c45f097546463f087d0a31f17a4125518d8bd245828c5c73b0d931ea43645189876e0f82191c03d04c6084411a43198632189419151878dbe1f3c37d518588be13aa082c105020618ea8c1c2f306b9460604982890b7145fe3168639096141068bf904104c2413a8bfc25d04be41628bec03b02d2020a8b7c551080645ba8bdc211046545e629b83caa0ef41ac1f79072a0eb41d483b83f120fd41d61fc83f520e945be027916ea2ef013c1338082a2eb0404092517384ba0d028b8c10102d204928b7c24b005a0f8a8b6c3ff088d45ae3008448a2d301442018082a2cf14d4345866d0c75459608083170249458e20686010b0502c601c80b08e071f3c381516184c6013c108824a8eb71f343ad469b8d821f4434d461986aa186427046bd84420dcc35e515f881a020a8aec1870e2f0e2c8a846bd878e193405385310a821e5435e87170eca450c2cc8422a2b706040c2802ea2b3117c34684f1082e0f8289fc7e10e7d111689f8d30887f10fc03d8444a2af10c48aac413084144c689884f0a2a7440c76f841b22094546347828106c1450e2e79142a29f174c15451418a62193c2e49140a29b0bcc190514b86be0d8431285a50d41452637587bf0db1451e32585cd06ea1a528a2c7e30e831f543a05143814e0a7a8a0c2210a8144fe2868ca6a27b117c278513b85e20d5289cc7e10fbd44de32986a0a26b13bc31c8362a26713bc898c46508ce00ba2bec4f309d115ee2bd80810af9) (ReplayFast.packedGroup 6 0x3d408e534185f20a2c1b1533f86821cf4372533d82ce049a99dc32d0a86090299cc70b04791d8620785808de31d8437853378bce1aaa99ac583266701f426c533182624cbe008823ca65b05bc26c532b810201e42235329820e478a993c3ef0d8d4c7e2d185b705494c3e1a383aea0ef174c838c6550d4141ae086863aa0d303d408d46d5842a08d22a5c3150249018e838806320d24c7c837847f20ed018e98783e707d20fc4835906d0c02152a030c06100be018c11187090dca1b54992c119001602a23bbc06100be00340088776a61f41cc83b931f261e41ba991c4a902854c860808126a0ef4c7c837907707ce136a3bbc0a90eee046a83bd07720de4c7e1f9906907ce0fb4835931d876e0f2a98dc08f01654c6604c818ea61f0fd49879068a62b01dc2205077a0ee4c54836807707ce110298bc11925ae04ca98ac3e707d60fc4835925320d141de98a9069099e0f9c83b906d07d64c5c8355077a62a41a4267807707ce111c3009077262f0edc1e6531580ee0f9c1fa83f120e645ac83640bf810e02fa2a8c483024d152e223807901ca03bc2c185510a960b22989c447262301dc26c530f88fe41c2986c08d01be031a985c60f0c2e45168ce914506a14c2607580b2a60f09ac11a530584da08ca89ac03f22694c0e22f84b4a6031dcc33c52ff897e336297ed1130a52418a97dc58723394be636587c0a5ef033c0669048a5eb036c0688f28a5e7491c34b52f188c212d28d5c6630d4a46ac3d352ef8c5a18e425a52ed822200ba3e2c3fd0f894bae3b987e4a5d3083c11152e7854208ca972cd99060e37ea971c5cd0d314b860b5812aa5bf0bec1b152dd897e045c2268474a5b7039c05b52d982c2051296bc6df0dd14b560e48f2ea5a71ca418552d1822e0c2a967c43118a54b3631f8696a597171c95547778da61b8a265c6c90eee132a964c4c3097e3392963c5cb0d314b160838140a5872fec2188be8a583195c31d52bf80ee049a95ec21f0a7d4aee110864f0a7d4ae632e87b8a56f16341aa52b584fa0aa2959c27d058d4ac61108308a55f17142e68b10a55b17ac1cb86aaa5570f1c2a04b47968e10c45a952a98ce218ea953c08d005d49d62f59274a54b0e2494c52a382be04fa950c2f306c54a7e3388556a53b0bcc1af529b851a0d8294cc28723054a5e1bb864b0d2d4a5613c836f23a94a4e36587d08dff1bfc10252918d8e1b62947c08100fa136a946c63f22c94a2e2db82a886a70bc41a9528982ca0512943c07900fa082a8e7c18b03120d6c8e7528588ae123a941c3a306b94a0603b8448a4ff05d41a9527d85e60c7293dc66f0d5549e61d186aaa4ef058409f527587221aaa939c6df0d852906520850f175949c603b84daa4df0a041ae526d8b1a0d5a935c2f30c7549a613c8354a4cf17143239194a4cb0a048c15263812202c2930c22d0549497e1c4923aa4bb009417e525b8fc61aec8ca525988b2122a3efc7df0d29495e2f48554a4ab08541185253876e0f7a928c5e70cda10042078554a49f179c336855b0aaa09a42c240c18512030416347518c924592032c3c90ea201923dac7b5249b19dc925c75d0f814926199831aa48f1aec3e15245820e490e0b1813ea48319042b08678a47f0b1c164828504951c9639286c4a47b05a4092523b850e0d7291cc105024948de36292358e4a0b4a3e7c5c70f9d48ce2e68694a46304d4917c6e70d7148a604a91cca3fb025406351f7820e063216ec2dd05b6020a8f5c45909d1472623887750f3145962e59194a2b303b4105513b820e04fa898c643098a19da3f0c6c50e4a0b523eac45f09d11f3e1e3853c8f9b130c33b47c784e6160a3e2c3b707c51efe2b086768f7b130433b40ad806202b230cc4150c311eee34691308f6b19a48e447b380a245623d8c53324511cfe0d3873e8f5301148f547a78a6647da3d2c5d123f909ee01a827a8f3b05a48b2453d8a6214f208cc033023115162998544844b00d41124227806a089a111c03504450f2601b83c8815300c405440ab806202aa09ac045026904ce0228132826f011409b4131808a04c208ec033023902ee02180ba817f010c05f40bd808602f211fc047047d09060238240847b011c11e411f8066047a114c0350451090e0238242823700cc08d47938d0e44ea1ecc04907b10f5e02483d68a8f14cc2a347158faa1c52379c7d50de51d8e3ea87628ee31f543b8478f8faa1e4a365c7e10d951d763f0879c80271ea400947118f521c42383c7a90e0d1b4e3d486d28e471ea439146db8f521b6a3a9c7a90eb91ade3df86b68e1f1efc38746eb8f7e1baa370c7bf0dc11cb63a9872c8def1d4c37b47758f1e1dd23b4c78f0ed11bd63c786f48f2b1ecc3d247858f661ec23b9c7c70f891ca63e387288edb1f1c3b947598f8e1e523a8c7510eb11d863a887608e971e143a547258f0a1c92389c7850e251c263c287088d6b1f3c35a44558f9a11523a6c7cd0e991c2e3e6870a8c371ef430d46cd8f76186a365c7b50c35166e3d3859a88ab1db422a40658d9a0192362c6cb00c91b0e36280648d731b0c03240138d72004a35bc6b700251ad635a801286a31a1c1a843578d0e0d5a1a9c68706a50d5634383548d331a0434c44e18d0a138229fc5310a7d150629885408d7b173c35e52258096489290ac5372429478e02691e2a39b)) (q (ReplayFast.packedGroup 6 0x5ac24184da815b14dc2e986210d422f6c670874b0b6218dc29c807b00fe020405682a9054a02cc11a80230aa20c72056c40b0802103c1f3808100fe01ec29c828f075a37546eb8ddd1bd237846ef826100924f8497389bf1a8e120c06b841b2826049c6ce8101029e36cc0d180aca7c3375c6ea85b10c6e1884155831b1b9e4c6c9d883011b66360c0d093e0a7d703740678d7699c3101c1e54bdb8a6e174c31086a119c20f2c040874b27d214d429c824b17b60eb46ea4bdb8ba61884350874b19c24fa42d886370a724fac1558bdb04d6504618e823497b714dc2449413079a102435883ad17b6378c33a8de8a7d718dc2e986210d421d2c67093e90a6e0a84661831b281e1ac41d693eb1bc54fa62d886370a7214dc31082a5198645e418e8081046933862e985a70b6233841d683a50552039c059808d25654f362d885a70585338629a86b10af61d2c29c8dd51bc637746f4867527d2504467093cd1b065034a09824b17b5504e0af80ff024d50463a585350ba61884358857b1bd237746ea8de30cea4fa401e826107e600dc0ae86350922504ca0882d71ba550462d882cd0552500ca085413895e0c8c5ed541185fe04841a291a90e7602346b38043019e1b225edcdd10a6a15ec6f48dd51b3a0cac5e88bd70abe2f6a9f5c5350af637546f48b858a6a19d49f54b81970a2e02a07d40f1b1a0c046c2540f86060c146f753e99bae375431b86211b9e0c6c18093e8a81b01f4117812aa81738d42958e3a8e971d2ca04c535280f1ac42bd53e18a6a4f844c55405806e00d46f9540187f20fd472853fda7fa069c0ce8d80a7fb36340cc8dbe8e970eac358874a9b0f361c36153f981a6036c6ac53258d8e1b0c3688d918dbe4c926c3c6df023d26fe29a8dd71bd2351c6c18de11bba06ac20d89c3137e15844de474b8ba616c43a583a90549330e24483ce997b32f4661474b887e0ea43a54cbf925e35440d28d8c925f069ca00474ba7720c5c17f826d197e14d429c828f049614d4348874b1bd237846ef8dd11ba6150c2f786ad08891d2e6fe853527fa361c023874b1b2236646c4854307d628142f7892f04024f6a3a5c04701b600cc0a9874b140a0fe40d393ff1c1d1d2e0a9803301b639849fc83eb0e961b12a01c01b00ce02ca65fc5d3197e500a9fdc31727714efe735852b1ce132fe02885b10a6a14dc1ff83e327860aac154803d04da03bc9df8cbf0105361e7008e0d27f6361aa01c5350a6e0f8420093f6a80306a46a053ff8bde1f826fecdfd1c3a09447064dfd84be09546fe53f9a7f2390a9fece351cd6364c9fdc1a714094fe60d3837aa7ef39946f185251bc1399629485271cc94fd60b893f38802136a9f8c6ed02654fbe6ee81991b8535fe6c8849f1afd46862de91a0940b14d450253ed82ce04aa670c53519ca336666c855f19c1310e6248c450ac2310a506c101025128165068a0513f715942b589faa7d72e045bd8b858abe2e125bfc56116fd4fa629d8b7a895f057c25753e78dae02ea9dcc53927714f9671486751cdd4f8e01180b2a7c3261c2b08984a7bf14ec6ee53dd829a04ca9edc0d90fc14f660598023024932fe0b193d6997b14d465f856119794f5e31486350a6a14dc1f084b6940b14d4502856113f94f5604180af23514f4e29a853904954f4629c826f04694f3e21d83c71ca14f366ee846f1bc51fe629b847f07991fd63fa87f901054f2e20283caa7930cac6ce53b580764ed29e3cdfb1b320c147164a0d8a6a281e4ff8a0d0abe281a989c40b26254f166f28d5d034a066c6ca939b1b914f0e07584488e4b1c9416753bf82e2020c13893bea7830c8c16153bf84da0a9a9dec0eb08814eee0c2818123514ee61368234a76f193c29d8308a76b04049d9c08f23514ec624192e0a56f1f643e88785227e4adc2f853af8bb2196c8ce4c098a1230229d6c6c50e7a45ca9d5c59d0b4a0b1a991c165264512be07f8124895b12b4257863aa753099c12553a781fe057c0a153a5842208c29d1c0e901614e8617c828b06b94e7e0b38124a00f401c760819f1f014e760c5929aa73705ac8ba53598c824d629ccc04d009607ea9cbc1870fa6061c9ca83648fa718e43e953958b6e0a2c14687baa727199c8ce53918a6a19c4960c45725814e3e8ca92470ced4e369b785f0a71719b41c693368f6b176c29985650f694e260b181448ebb1d743e853878fb21e142f847d389e210643e9538588be12c225cc4b9030e16dc1b253838ad619da9c0c08f06c14dfe27991368fd71d1c3f5919ca6fb4d5c29f537b8da202a29bcd3570ced4dde33b924b0a894dd639387c2a6e746742c9835088db1ca43b987b9061611b433d53718cf24dbe3b987aea6db1da43cc536b85d21b2a9b4c40907954d9e13c8350a343176432d856b234246729b2c2a505560b8c0595363882e0f2a924c7e70fca47e43b9853f0cf2087c92453618c5a0c6a9afc5bf0d314d3e9a787e6a6bb0bcc8a6831b02d2049a3c7c78f0f594c0698087e4a6b715ac29f93570cf14d662b5853ca6af1e3c3e152bda3f24af29aad13923390a0e15682a9045a0a0c017535386e21a629a8c55f0a794d3e3c285f2a417482c29f534d8c960dac34a51a1a34217c2324c64923294d2e014802302724bc29a4c10526794d1e0a1810b8216042431d5345850a09242f482c2a687) (ReplayFast.packedGroup 6 0x51de07091fca8eb0b7c24a54738c3a18b418e5471875a1822a37c0e70163023c058546d8bc61552834c14b20d15176015945ca8d715841a2506b821e41aa055c087015551a61d281fa8157032c0555467806e0fc436454658802020aa31d0c706524302a30c5ed087d517e07280c68a9b15341f042ad82de136a151c2a30b4a0ab2a2ec4a907bd516e03b834aa8b304d4a2bc6f107b151560b793e8a8a7103c26d5451a61a4acaa27c171069551360b8944b881e1362a24c0e70165461e08c91870409511e07080c6a88b039c058544383760812a20c3b707fa0f32269c40709a550fe22c84eea87b1cf437752c583ba4b12a1dc40107bd50e60838142a86f023406f80b2a82307a4a08543581fe07bc0a0543384de45a2a18c0ff028550be22c84eaa85b214c4288082a857102c26c542982021542993c049264d509e00b801d0105509610a82fca847005400d8082a84304140934d918d9e3642a0ec40b01da11028b5c40d22d50c461888234a83709d42c05419821e11640ca53a584c64e9208dc033023550560f1930ca82305949624953929e254c28b895ea817037c058540188ae12ea9f4c03901ce020a9f0c40b08914f6631f8694856f0abc15b85b8a7ab127c09953b381d6024c0584b7b81ee0c1408c471384a62dea362c6c50e7a0d02120c713048115460b58550a5ff093c1078226a4a70ff4929515f81de457a2bfc40d0afd3a0604580ba8e7f1cfc740819d1d15462e2938e709b8f02548d44db7a8064eca6a7c5b11a9d35dea078ded1c3e0c1c6c54d65819a35da6a7c2ab260e0aa2670c483282533562b28cd498d70c0c0aa811897b7052c07a813096f70c9c1a0474b8abe31aa3a4c53516ee2dec2b28b788e47500472c83f11cd50dee18392e88543180c2bd411b8d9202b6371811a810b174c2d8828f0d221d2c05694090e9202141bd82a1054a2f6c9f08d4f19c238746e6825d01b235946d8872305fe0c0c2578d989acb056429a80fd036a081437c86e702620cac8b08e0c9a9f33847214bdb8ba616c4152853707960a3c9fe941b1a9e08bc6b294131b8e06747218e311b4636dc1fa8045278617b45ed4dc79b9a370c6cd8dbb07ea01145ed85ed0bde4f0c6e24db79c86383c6d18e35280217bc0228bda9acb174c2d8892f02460484a0193d49a9f14e411a8d1380f201f49ec42a186f618dc2d8808506c614dc2e986210d421d241e59409015a1d2c2d782a10636353c9fe941b1b6e4ec47218dbf1bde38c471d853b0cea307c0bd8d1309e644f497f8cf89a9f1d2c042940927c20b84a0c437b810a1d24a0480ad0e96174c31086a10b6218dc15582a904d64c1c18e837b283226fca08437b9b6e36fc0cd8d50810b16c42e9808506f60aac13582a886f7021403c931a810b1d2c0428067263601a400e801b0ba6188435085b10c6e14e415582a9046a0c7409384f325060652042c5370ba61884350874907965024056874b0b6224bc31b8539051e371c9f4807701c603a4155823505fe0c7408081272352120c042837b1a9e05646b28e431c760fec8c553e98ba61d242d8892f01064c6c0a485d30e96371c29b86210e920f2ca0480ad0b6224bc31b8539051e0aac11a82ff063a04040af816b2352021404a837b1a9e35947218e311aa238ec6b88da307f6098401b80d3008606f49f386b89acb06a46af8d551ab634fc1fd826127d1353e70f81a91a9d24be01e803905551d26a0480ad0e96174c31086a10b6218dc29c828f00da01d403d807f01020f9c6b28dc7125e4c6c155823505fe0c7408081272352120c042837b86f6390c502860728150dee348837b0e921b4c6708d5f01a602a2a08ce2d1c4e2814303852b1c4924be4978e431c3e4c6c8c5c15904c216c429c82ab197e354411a81010062034c17f81272352120c04a8e3b1ae219d4021918a925f16c429c81a926360aac4978d5f1a9e08d4080826102b20bfc09391a90912120c04a8d551ab634fc9f4c0370cea010c066918a9b8f16c431b85390c420aa415293b5282135961f3808100fe01eca0480ad0e96174c31086a10b6214e4a0a93fd28360564a0e82a9054a4fa411a82ff284206746e68dbb1b86098406c80370166008c04681271aca120c021941f1b8d50860ac807b1c86383c71880d9006e02cc13083e700fe008c04681271ae2120c0218e3b283f1b2433a873b06895076056941527fa01fc03d94090e96174c31086a10c6e36dc6df819b1aa20a8418d93d89b6f506c9fe86370a6e18840d4819d1a8a37341508cc3063636dc6e193b1060214ec6e3867516f5506e70f819d1b79505604094090e9650549f09419a81202b43a5828f0d22338431b85b106c614e47218dcd283208d46fd830112f60e8c1a78e4ca833390c31b85390c420bfc18d837b25ce1d246af86d301a6505e04480a8a82b16c40409409015a1d2c2e98539051e1a44152823505fe4f843588a051c86387412e80d90e470dec3a48723059d4f867168ce18d6228125edcbdb04ba383c0ce8dba97b70564670819d1c1e2f6c7184ce182b236ec6e18bdb806e4f6a056c535015a33843d1874b0ba618845ed86a119c216c431b80ad137e0c7498382ab01d20eb49f08de8a60f14e49834ce18ba618843508bdb015a26fc31b874b063a169c2d8853905520a9411a832300f202cc04682c4937f))) (q (q (ReplayFast.packedGroup 6 0x14cca8d53f5896a4fd425d53ad84ba4eb2ab8c3710d2d55be321844d0982197cab6ce390f7155ae3d89194aad318848bd831aaac7558c09e81f2aacf0b64a6855658b8e1f3aab1c5b7082e1064497802eaac302d4a63809309dd557e0c39184aabb19bc31d551f8d1a19bc3ea91850b5e1064a8f51d584f2475287cc03f007643e2a9ed53d2279556e0cc8fa6aab300f401d8320aaaf029c76f52ab8bd649ea3e7c333078e190c3ac876d25561f3c10f86750632044c23b54c582be5312aaac62d0d55554e0c386188c371a0c30d5355a6aa1f42985c7432615186e925861b0f721d1c985c7e526e5492e2cb930a8cc71584920924b0cc552d62f294b4aaa3101c26d554b8c4612ea8e0c68b0bd64702236c46d0fad53be1cc818729dd469e33791a69597552c565554f83563a8aaa6c4372259552eaa38a1aa6d719849b555498bce15523dec65f25f21ef2aa3c66f2a89545e3c2878aa393131432195170ad647248fc86110f9219da8e4c643078e4724a8b55458bd60e6c35555438cea419a95cc5332571550639687dcaa7f460405a553da36a54ee2d7863aa36b0bd48da5539a91618eaa9bc027005a105c3dd553582fa05d44fc5533833e3af2a98c3c7083954be08b888288d719dc23592f6aa5b013c028855a8e2308f438886ecaa57549c3eb8696a55b19bc95655278cc2549aa94c4150841549e174846caa4b175c2b2865d0a8d548e2c88420aa43159432e8678a40700ac0169202aa3f41ac0c64775818603c2366c4710eea1b32a8ec45f0c75546e2ef86c08f7b190c3de55198bb63292a8bc3c725ed48060478194a0bb41740d28fa28f7b197c3de46138b8608842b5935b0a7e184c90055158b7a15ac2f85513886617c23c7c78f0be153560bd8a96a9a309f4a6a94d1231a0a92a5dc2f5297511b6321846caa233cdc0eb8fd6a97709fca5d550f850a092410e550d807a00e4151550b804e00ac0c655098b8216f463255078056065aa73c3c729cd5416124867123f5540e05385cf053954061358232a9ff3ea477381a520c91e562e787949e673f4c0eb8f32a9fb3cb40eb8fcaa9f706ac83254f99e6a075c7ea4f2b838207147884f0f9e1e3f240eb8f2a9e1f07040e28f0ea9ef53d40d58f5703ae3c02a7ace7903ae3a6aa79c16926414a8614092a0a38b176c8e254f1850e0d829cad3950fa60d8a697cd250ac234baa77c3650b5a16dc355862b09e13e467c8900f033e3b529adc5bd26b53a5e0d381a91d2d53b68c080b2a9d7069c0d48e88a9d319844d15365a6ca023c15554e78b7a15ac97b878f0be5538607480b6a35f538482143cd804e46ba1dcc3b9079953961ca9298a9c73fec0d18eb0a9c33b3c0cd900a9f3b3e7480a819f1db9537e02883dd005d53762d584f0a9b703ac05854d9849200baa6bc5651a4543e687f8f9d08de43e2a6ac2a9286e0b02a69c44f09c1534615494372565533e026804b03f1533616191cd0595532e8bf91e309755326342844f0f6d1dfe9ca87d306c9186614391908b3710542cd87950e8e1dfc30c54c7811e02d295ec56b0c8216f49a793af059a1f9c95e82a4a6c318749b0526184fe4982a62c0ff02814e269c4814502be0c72a61c593233953062e286470a7d46d631c82f7236a13c2276c4eb09da119ca5fc419005d52f6232841709d152ee116821ca3ab1a548e991d4a9731744a58c28105494d06a589340a60315ac98093aea69f17642de93af0ad64d3aa5bc5e504fa0b642e882c306460a92a5ac27d0ba216e2a59c64f0ad652aaa58c0250052063aa57c5c70b7a311a9b8d3710be552b6012827f26c94d5e2e4864f0ad652ac9ab92baa703029c1b98ec0812302d40489380a5d74bac9d747df8fbe46729b3c2eb06ce4d9a66ac56b19a952ae19c86610cf1473e34791cea4b716fc92d47b58cd21ed2916c05124591fae33387ea9813140c604534b80e24d2a951c0ff25454cee12a933a8ec309d43b05335881e4cd2985c58f2615529617894a4a72717649c9549582aa52528f0c04d23c12dee0aa8b7aa7ab05449ea437b849e0dea6dbc0391b6d490632e9240a93f0594a4f54a982de50aa188c26d062150d60af9434a6b309d4a2752e9849e4ba297bc5bd26b1353e2cf8d4e817f032c05f52e784d64b9a97ac0d125ed4abe06e92f48f6316fc95746638cc61ec23d4c14b0f511e9e33187a68f3b00ec3ce53e7819e0b4c9f3871ca8170234a0554a782ce4c823fcc4070ff14cde3369336a3130ff48c4517b807a45ea3f5c3810fd64662a52c27907020d4292dd25b2725522e17b948aa94706947c9514585b24ad22c3c5870b1a4512a50c26b0461153e133854f0ec1527e2558142a93b03ac05b549b8052050a15fc289057e025aa4cc5d10c11525e07480b08eef1ddc0305495860a047aa49c0eb263552462ce85ad0549457e139915ea91f026c04c85b8a91b03b4224548b85ea00baa44c0e50881521e3dd8189005d47860b091e0a4d71a3c935441d88261072a42c4c50cf618442385483a34617d2a40c5370a6a18d431484b119e70ffc1f04a91952229e42898a968a2b1454647851919e5145628e851519354c46246848b0cae45d2164c07b26210b0616485ad058151fe29985d70d8151f68c186550b4a1a82a3dc27d05ae4eac15445418fb247e42a054798a6e0f329a8c5bd26a1) (ReplayFast.packedGroup 6 0x573c507821f0ba20a922c4ca010d1a0b5c13e855d0ac215ac5048a0f0a6a17a42e88609296a0aa44e2842f0822027c2e3842089bf56fc45f837109be14344b444dfab7e0dac1b8863f070219841788ae509be164ca5282e50ba22bfc3e985890a1a144428485b70832139c15489c9100a253ca2495628fa7172c2e289bc8b13162422591950fa213c489c913f0fa52d1698682c495ff14344bf459389be111427d44dfab7e0dc431f83810cc20bc457f84df22ca16243e8850d089644e489f919d0b260d5c0b984eb13952bfeadf83710a1a26d257ec44523712bee3e187c10d7644e497d47cf8ee61f3a3e9d19d02e61f4a572c63f0702496a4efc5ed0d65277602380450661137e8b2858909be1f4489c913f2985260666d89dd06e256fa45fc36f2b7d1f3e26287cf0cf5111628184448fd71914a55446b845a52b2222c38113024ebc3f391f908d611a422287eb23424bdc21d8037117e10f23f5c44513bd1d162188c948e33171c13c959b06da029c38c87eb0e8a16443b38525084111ae281846a91f30cf419d86fe88d70e0457293af0fc61d04235844513b6566c57d88f909ee41da21ec381275e1f9c8fc87e50cc20bc434385310c824d3c98091a125ee1ee406e833d067610f41da806491f30e049d787e50ee623e2572c50308d611143588ccc88d711142358980946314344e5446b87020bc4235850313bf143464849818d62140c222850d192923e666494b316b91116222857d89e644dc2d1857c8c374bdc40683bf097a122a222c6b10c3611141c095b911f246842888a7e888b0e0422293af0fc61d0430d86b12bae566cae58ae491f310dc21d8c30901b19049c144458c361ac466b864111f223dc1c086a30cc252bc4c08655101a12f42618cc12a4e11143528561249246ac1e9917e901b186c35889df188e52bc40687198c82198413c959b06da029c3f587450e8616443b387190ee6108c8a1853b0ced26061c0866105e22d7c19c8981101b572c57f461b8d62186c406838105e211ac286851114dd203640684c50c86198451887e50ee619ec2868c392aca327a518c381233a1784985480d95fa492c518461b8c362032408c437087630d2406c6b12b960e04178850d2ba91fa621d8b448c371ac49b3865504f206cc262864307021984178861b0bb24ebc23585c30fd61f9c3f287e906da1e143b986bf137a2034408867b0cee10ec19e833b0ae617d429680d90dfd186e13c861b06da529628689d08c37190c1c086a30cc20bc43f5861b0baa17742f0844d088a237464488df2b394d9e13c828f0d620e04a5285d926ce1fac28695d2a94b0a3cae694a4abaf277c4ee95bb136d56e62888a80a61714445394afd94620da42888958946314445184ae595ca56ec57e49818c8a2604adc94d326155756579846b15e1574e4bf836d156557461df8492ab9f19042e3853e957b573455e836912e157361b3836d131126061b3836d1301572e1c7959eab9309f415255c78a1a2bda16cc27d0bca0b641615155814e173c8aa55c58ce24622ae1c38f058557068c48490ab7f198431f87deab7b10dc21f9122ab7710ec8d055b9a6ce088466b55b7a75e46742f08cb0a4370e04330919d0d4a178490d8511195623a447282df14ee56c61c794d8a94b492c1c086612b621f8c3a094a50a1a2acaad8d3af233a17845a955a98c860bc4ad447df85e20e042c386952b621f7aadad50b07c1516e03c945aab6719c41ed84b0aac744f42d185b7263e0aa411694372ac5530ea6183568ab3178c2ac55378aee19c42f183db0aa91b3629883c70d9900861c781f480330064010950b2a6d549e22f868d0ce256b4a9384b08fbf161c3ef55b18fa2164c89f9198ab3b1a34ace95acab5f044c18c52d18c864b42ad6c5352551540e1b69502ab5716ac89e55a78b0e569aad4c339022e0da418555a78fbe164c9aa55878212051a9aac69b06a1163e1b791d48b13561c2c4858f26aa46529bcc643078e4de2ad2c5ab0589534e3948308a3af17ac8eb5319822e0dcc7d451a786c20d7c2d695548ef316c42d6868f234e19bc83593188b2b16543bc94d2a9930bcc190810126b91dee3bd844f09c21654a6452938a624a4c93352d186720ba41bb92d083130bec0c4835eab4705b410552d3a5a61f5aad0c4db096d567e2e994d0a6cf4d9c9d7559dab22549e17a91b507ba456a954c45f2551492e19c838105e2196c343930b2496549aacdc36d2949534616b94d088d711ac9d7559984f21faaacbc029031956562b286610f3e1dcca9283270cf1563e299958eab27042c0a354d98bca117cac883dd09fa13a48c285b708320604a6c82c2ab2319c422f84bb0962155409d9452ab1f15943de558d89fa4612abac3712aea55c292dc5d924b5562e8b082c2a6f315ac9bc92f6ab13283409482fb06bd1e5620987948fa7164c1ab44b9830e1f4c25c55878d021edc3dc87e30fae4beaac2d48f03291ef6321844d0f791e5e0479448861b088495d87970619560e0b984f09f0308841b98f80ab03197c3b7557fa91e06323b7c643089a1304365876e88d715ac298865b0d06190c3f387e523f21dcc23587b8aafb0d5489f8790aaf7071479f53678fc61d049b3557985be0b02abbc5ad05514bee97d9194a97f52f4a5f84e8aaeb1f4489c913f26e555ce2e882a8aa37)) (q (ReplayFast.packedGroup 6 0x2d9c2df91950fae1dcc89885650f7a2d92227c9fd118e1854321868706720daca95444b93fa1a44463844b0ede0b4423484d1098a113c27e84690d5e13ac21f912d0a5242041d283ab294e4cdc89390ff06320c9c8b090be889f1314168846909a227f434888c7089a113c27c89e506e244624fec8c7089a0b443b786ad08d2134426286af09fa341c646843f2a99231e33082f1118e1a443b782d108d2134426289fd09fa39b24fec6430d0e4a4c3dc87d72ae246542df86af13f9231e46385310ede0b443568b7919f5231e3b786af0cc21dbc34382f10c861edc16884c50f8644c453286ad0a16231c5758ae51539231e26286430d0e231c5758ae5154929963568a650d5e341a532c687098a29925bcc76f243a14c499b83930a162a72575c6431a5e563c4638d2094cb190c3db87c30cee159468187bd8cda49d23c4c5650ac22de23b7c2d108d20d5c3c4844d13de1dbc348837109a2131427e91188edf1e24226876f05a20d5c3588d0e8f130b44321846906ae198417886870f121ef42688a652ae20dc4ab787d694cb190c9498a028f7b1ef43c483571303141c65c47bd8d621dba3c4c4c50ede0b44321846906ae1984178868713de13443588d0f2ae20dc4ab687d68edf1dbc22682d106ae13143308d0918b24de467e476f8ede11a426282d109a214c41ab8c671a4e10ec21f8e628edf131432186610d0e0bc43dc878914ca1dbc3de82d108d213441ab898118ce280c693843b0a5a07f40cc81a5034e4bf480d94931dc9299616883570cc20bc468486870c8613144638cfc94132bac93342d1986a0b42496ca9d0a1e328a2cac56b16bd11460538af885a3486c692892d0b2a190c23483570cc2131463282d114122e2c44183712ae21f5c3e88773227e44c46378a3705be0e3ca6c8a650ac22df2168c92d098a486c69285950c8611a41ab866105e21a1c27e91ab06e255c43ec87d70fa21d9c3b9913f0cf631bc19e833b05a246140b983550b1a09e45768af924962c5a168c5ed08be125c234828f0ba20b94930950d219e38f416887b90e42114437581331fd60134ac68107297d46ae69283570cc231dc69685c72355496e555850f1971492e1e3919c94130d5c4438a091285486e90d835712be143c4eb52498fb21d9c8ce521b8b2a3494496846906ae19844128821142e280c93387d70ee644c42b08a0b23730b7cad851ab8c860f1c3e787650fae46748b28cb8a3430b9430493bd05513496358892d925a1aca575c56115d5299632183571a6a2e0cab8954125a124b68d0892d14ca46e2652c07b24e1299633084c526f20d5c54f850f194924b669291a10cc20d5c2628c65125a2d249bc8b7c925b16548d0866106ae11a432a91ab2372170421d8a6512594716a6380b5083244f2496c45f0d1a24b44948d230a6a4aa4a93959d236a0bdc17a85ab030a456ca6f921507a20ef28dcd1ab06ae319a8d5d1a10cc20d5c26285bd0ad64de440687c90f0a2d7c61f51a19a4a0d5c6938357098a31945c38c710c8619841e385c70f9e1d94659919d886210728ccc78516bd450e2de856b101a4dbc5af4d2586ae19842628a11138e4de45014cc996be275a532c5d70aca29922cac595186b19bc93a459586ae16544fc86430cc230d426286b11a3a55c43ec87d70fa21f6c3b38773227e1afc898867b0aba0ccc16f85e5199214b42179499161a31748e38c9a99930dc46378a97071e07f41d74c6f85e20dfc93f4c3586ae165468b83570b2a30d468a4c658c86198419c95a926ea19ea61ac4c506ae165433085bd0ad620343e4878519362d7e2ed84370be11dee2eb85f08b2b190c1ab866105e21dec2ca8afc93bb1a44359477b8ef60d5c3588a008ef719841ab82f10c862bf40bd877b0f8644c44ee856b15ff14046594afd8a02275a2cac17b089e1a1cab887d70fa216543dc4aeba48e44c2572c393266d29969c691309413198419c836b25e619ea500c501197127762808ca49303190c2b586cd18e1231e29892f9101922fe07a93168fcb17048e247198bb610dca8a45f58b4644da2f0c4c31975111621b85f4887b10ec2e085f486af10f426f8445070219841ab919d0bc21f944ea8af70e3230f23f2c44509be0e041ab8661233a17846514357887a137c22287e50d0e0bc446385310fc61d043f38767087a137c222838106ae466445f959b138a1f4c4ea48bf92ea2bac0d185c7117d231e3f18741087a137c2228b152b36280245fd15715ed1f9613c95c68fa717843ca45898a1a328a21ec44509be486426f84450702198421e8589243656da2c9c38f018d16262c987e50ee61f9c8fc843d0d1a0b5c13e84df088a1984152821f0b1244c44c095cf1895162616b827d05520a94351855d0fa61aca21ec4df088a0e04330843d233a178428895b70ba2559c1c78a76887b1624178866107021f9439889dd0fc61d043f3876723f211a426f8445087a22fc2e891b8917f0b5c13e82a529a2087c1c788bf18ca2994320853f02ea49b245fd5cf0a222a7221ec43d0b27174457e443d8aba1a3416b827d09be11141c082a9054a1f4c2c98c65118e10f4637459385ae09f4154809f0b264af4a84915719451f4ea1b85e50c120b140759161016614d48c045939a4a171c8ab8cb08b130e043f3876723f20b5c13e84df088a28042c489c52b76) (ReplayFast.packedGroup 6 0x1afc3d382ff06821cec5d988a313461b2421c82030a5915563d386550aaa280468e45558f4e19545f086550f4e0d4c31282d12aa630ba238c35309be15ac3d3855508e231c432b8ce70b8a1d443ec8767249632ca2aac4df08e217141a985610f4e195c2aa8c6d19c619243ec8767249632b2764c2d1176508b611692648aab18742ae905d23f6137c23885c50f4e0d4c32a865726964a343ec8767190210c48ce853b0aaa17442ff917b09fa42a22aac65520ba195c3d3861d0bc615742aa944123f6137c27e89e323422c048bd80a7269e3bcc29d8ec8a69f188430f953ea343178c172949907fe09f48d0534b88e241741a984df0b8a19243eb863d0ee60f1c3b6956529092bfe57f8d16a5ef14045d952eb97ba0b4461451b993de1f3e28389d688e30d4c32b87a70caa33ac26284df0ac234d465c905d0cae1e9c32a8ceb06a6137c31e85c7078e492c3b2876d08e218443e751b383be51da64dc50f193541763d3905d0cae31341a992a517de0b445d0505d8cae4bac82e8ae514b5417697584df20ba4a941a984c523661f5c3b992f70cc20b4440691b8a5ef2b9451c52eb8cae4bac97b53318d5e311a97bc50f18614bae28792a506a62f8c1688b94a3731abc5f4505da54a0d4c32a865718962fb41688b9e8a33146461f47a78a221e9a612d05d1dc1282632d92ea8f4f4cc4286850906a61e9c5048a4b86ae2e92504c62525ee554c286850917e51e9e9a787a7009a189497b955314960d4c32d84df0caa195c28688a717fe4d2c5048c2523722fea9a7c7a7009a4bdc52583530cb6137c32a865706ae14345d8888b0b8a19249a58a090fae2eb45d587730bc6564489883dd26e91e9e31292f72aa60d4c26f863d0c46187425a84bb097a0f4c3d3934f149e0d5c2868baaa69f137c30e8623096a12f425d80510c7a0d4c9a785c508024bdc525865b0caa195c1ee936506ae136c286864900e24d2c3eb8bad0ee619dc9bac55d2b1a54148ad536f8a1a2e329b2c3530cb6187431184b5097a137c97b86252aa612ec028934f24ce1f5c3b9880d07ba10049b293678a1a2fea9b2c3530c7a196c25e86770aba4bdc32b861d0bc6155c124838f09b601c40b7915b03e94d3e31292f72aa619549a7850d17fd4d3e1a9865506ae14345d8534ba4ce1f5c3b9865b0ad644c2998c35326620d5c2868a3aa6634a942868a48a62f14242868a6aa6172e9c1ab8bf4a5ef0d4c97b83570a0614345d352eba5d620323d3c65b0f4d4bee2b09376a5ef140c952850d17e9292e32b850d0a0631ec28685110cae189497b8a4b2aa6195c5f84a4ba54a292a97bc50d06a60d5c32b8ba28f4f158492687a69a7715aca8945718ae20964a604bc998320d5c5e44baf97e20d5c5d14acf86ae2e7a3efc36d159d19961ab89a08b134a9452443538b12140c1a9850d192d0d4e1a9858925f634ec97b866506e218f43ef851b175d0d4e1a985892603143464543538c7a4bec69d84df0b8a4bdc2c486550cae56340b9835325794bee2c4850d17fa162428485030a1a195432b92fb192e061cac68c8aa5f7162497cc50d0a2229d297bc58925e714344e952cb8a0627d295ec50d175d16262c484df1a76171432b8ce9257a1f643b38cb7249631d295ec5891a76195c67484df2367171432450c99a36140465b47d3852a4322148c76708260a443e945898d5e162269dc5890caa46cc3578d3aa40f481c84c51b38caa46ca1a9c37107020d4a8e7c2d705452f1e1c08bc69543157c55051b38a1a32d28c3d2a514a5307e2878cb6976f157c3bd492d81ee054c8c34589980a4aea26fc4df17a2137c9528c1f05e2162431e8c051a56199c1c0957513fd137e32b84df176e30144968cdc980b187493a492d86ae4a9460244df89be24b2694c40304de1612526c5bf0c9124b68d9892d1a5229342878bf69a5346cc49682d11a52336e2878ba8925b24b45728cdaa367336c9c5892c845b0d6c8e79365045a46ca95dc6550d654aa6019803708ed34b62828a9e9a5329341688a3e925b24b426f8cda99cb179416f860899b74a9466b44df8b1214349528bf709be2ea2496c92d179a0b449528a4e925b18f42c484c5125a308632e85bf0aca4e3a496d2a50d5e30741688bce8ebb16fca92875d2329162632a892d0caa16246968d290cae336c30e8c2119bf17ac3554c21873230822c4c6550b1130865e982d1184133661c28b8e99af2f541688c2299ab335c672856119bd108e66a8cd885230a442115293812a47da93fc40107c5302e04a818c97f3452ca464a4f9816293c2878bf8a4e30b94ab9526d8d8e1b6490d52618d6210fa605cc251816141c5fc4c25aa8e30942868bf8a43b009401481948dd71bac3879330a437021c05d51ab82ce45d2893c50116b143fea47818ea17f008c03b81249cdb14948764e63a28e0dd411094d30fad38f62b28b5e9a5f548c2f84d258b321082690d4c119fb47d49334cfb82f654a429481b0823703d408d4c658c6e55a25bcc1a529f52bae034934a953b1a34ad64a658c9a4b2a4fec5c925750c4610a8310918f0b5cae4478180f216123bec5d3226d1a6e2b08d2686a71a6c1a9476f86d20db45614597881611022c7c66d2a9113ae3be87810f721d1c2cb8354889f17342c7444b86ce2c9a168c44f13fa231c226876f05a2190c330844b0d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x530429a91610b4e16c492f82c31a462b8452b94d30d620e9434d8d3583fe37a20bec63702fa497c4d9417d8c424d3c31b831b0b26530429a9161063a156c2d385b11a6a05f408091a9012a0b1269ac621269e18dc18d94c10a6a4584691c5a70b62570a0bed34f0c6e188418e92a312be4d3c3108637063614e42c982330102530469a934f0a6a188431b831b22c2348c0be85a70b62167c29b83cb142e280c4fc89c7058a1ac49bf948914224f3c4f14d3586de25da2c9c5350c424d3c31b831b22c2169c2d8859f05ae0aa416282c3011a037c2c94d239b72366c1958dbc970714d48b085a70b6214e4035804b04660b5c1624b45a792374258ec5352a5e34d49a786370c42548c70f8e2f071e2d1458e831d18ca4a8ca924b1d8a6a2c746918539046e47b45c14b458a6a169c2d8859f05ae0a9415491611689548e29a863724be548c527552f8a6a18dc0428b1d24be1ac4527857b0d36390c1b68a0aaa5708846f655259b460cac70052838b6218dc941552386e2282aa8ac56118594d3e2d883a10b4e0ea4a8282c29b6312bc6d84d31aa2a377a34dd34f0a6a2a8c34d8d30aa3b14dc9e555159ba2150c6f445418b8a191c2a09266aa270fd41fd8e52aa1337cc97f8e02aa0b14d429c93a8aa0314d429b83e09bef37dc2378d848c3353bc30c54fb8a7637da9bbd3771bd153be0bf818323514d9e9b38e16a49b349c9268b86a9bb2f8459a836b172553665d08c4d18ea0b445f754d7a9a62c9c4bb837115c1534ea698c2f06f226caa69c36f06da285aa65c40f298709cc3d353838a6a4e0c58b54c18a725402a57cdd30526375a8f7d1ef06ea0dbc5a154ab9aa238c420d8e34a91f47fc43654859a8e374c14a8dcea8ef0aa41195465881e1e9a9efc59f0b620a949ef8e1ca8bb01ec03c87a6a89338646fc82951ab950ce1df8490a7bf188431b831b1c5a37ec721830105262b0a9c9c5350a6e12a41f15365890a4d929c6c37523d94e0e592856116394dde9ef8dcea6eb14d45be855f170532b62eb85db19594dce175836b06114d9e6c4846f1c21184629a85370c214d3e29a934ea6cb101ca3c534fa69e15ac2af8d32a69f14d4a6b8d2aa69703fc04e524d84422c82247cdf90a7639521e7c6350a6e1884203848f079d371e0838dc68a8f19743208561249a151a850c303060a4282991d52f10414b7e20687a6a5a72e245be856117054aee50a8a030ac2282a954cce719d215ac66e525b81a6054c0d282048327102c0c9524b8dda04da3fac37506f21fd226ac45709a947ee9698694a3eb172c31f8565270e45928ecc191031a116401294be984318fc61051d38cde117c8a251a180da01a426c47bf8cba1efa2f3c5e70cda54b2276d4bd22b613b28ccc3770ea9460601e9432a0bb1004a2e932292730bccaa9447188e224e482e5145809a014425d505da0ba45142868a72a28b144482ecaa70a1e32ca694c62d299524e66948471036641741c58938a0bb34a40c3905d27324e5c28688dca0bb0e2c694c47126ce30a2682c2d7054d11c6682839308e20e34682cd051a5134ee8a582ac9a6f14948364d29a55634a42878507151534a6539850b191134161e48bfb0792141caa38c0c8793061ca77862d0c720f2249ccc29154e24e449b939699fb02cc05b85d1230133ae028946499c70384657d45b075d31b62e986a095472a8c69b850d195d1b3632686cc980b44f42d5927a954732bc602850f1545301665795470a0e3412500d1890965228e0d28ede8f9b174c9bf466987fe0f8a2a4c6690a911ee60bc868d0b5e1064a9c46998d1a54ec278458b82f21a3422f866f2a7910963e88698883f10942c5841e8f4f14d42c047518ea247d4532475787024e4a3aac5bf0d291c2633393728caf09f432b45df84de08ca2a4c5df0a911c1620b83bc8d6f04a450692de8caf17ac8ec4655811e00ba301c68d2a390d561aa86948ae3131425f8d0c8adf07d404a81f88ab705e401e803b063d14f68bd855b1a52155a116c17905e655641164355a3a60d5226fc5292241015e37086b700ae0462238ca510a1e2fea0bccc0502f111565e082d1182110e612b82cf0e421c14363800704450f561e2856f0a790f26a6e86aa876b0dc49aa4353a3321f6213dc65f07aa177c97d422d845a4a820bcc4390cae1e9c5dc84df0cae1e9c32a843919d61714238863d06a6180c4f192bb0f9a48243ec91f90a7a53043e8913f0fae1dcc340853105fe198433c86770ae20fcc9528c0705e21cec3dc83b507921d5c3aa870904f61e4c0bc817b08a91f361b88379180e2c0417294b90edb087c69046038cae1e9c21c86030862320239dc65f0f99180e26f863d0cae1e9c32a843919d645943ec87670b8a180c8ab8c808c07195c32a84710e761db427e88a30c06181c89748a3a1c61804873476d813e0d4c23884df0c7a195c3d38655087233ac8b287d923f2573c10f82cd052a0a8c580473b89be0d4c32b87a70caa10e46758ce724ce1f642e28785190219fe2ed8d3a8c23100c1f044758ba2451221cc7a70caa10e492d835309be11c431e84c50b8a19243ec87d723f21db43b994c1226219fc10f8611066656bc23a45558b8a33f429e443989be11c42aa85c506a619243ec91f9298218f426287d70ee619fc3b686770c2211d40aa86610a7a0f1412c92a90fb6) (ReplayFast.packedGroup 6 0x38446b98d5525ce090c7188df3051e0dea3d1c3e71b450e7ea82839e8dd30e9c6ee439f9c062f646d2814b0f4600cc02386e91b621b0c11e80f5029604d41968e45073a0e7c7084db18a6a14dc1f38da31b6239641f78db987c2393a6d8c27525bd1a6e1f386290c6e18bc29a86211ca60fb49eb869a9b4714d46d1439f81b20e7c6ee4da3a8361c8a6d0c39d1c892f66701871f075238441288bd91ca203741698c658a6a17b42f7857b1cb12f6670183a91c22094402380330a6a458c72c8b1d18ca1b0c06c8bd898cb054c5ecc3ab1bb91e8e12882551c220a8472c423d892e14d429b849d0942394c93f8e4e80030994701800102b234d2000c23d1b4a000469a423d847a00ec07f87a304a6011c9518bd918c934d61d68ddc98cb4a8c026803b01fe46a4062823b0b4e16c41654bd98366013429c81ef03ca07ac6b9809d1bba370c06692e71d02501494847a38a6a0f9c3d183e70e4603be0778b838c0e111a11ec3330c8e08f419383a31c892c761f3951307de22169c98e4e8c8f18dc310831d260d08f66c7815504a637cc1078305047a1c2c39a8340854314d4150456987ce530c3914243811a4e8a000c2430656094c1a080011be60c04718424386561cd4373870b0c8e00440e0813080030cac12980470a720d041a182ff260e08dc9e88e11051e396406c82cf0e421c3c3238243000215a4363476da98238c414781a901511a6e9168e4e8c8f094c195823c8c3338b46fd83011c85164e06680d91ad90e562b0855f1545047629a85390c8e2e0c08e85931c02092c0be8073072a22122c9cb1d0d36186469a411d97062c74323869b0b2604741be934f0b4e16c431b823b065a0c9c165876d1b4207a41b24b83963a1a6c30c8593023a4d3c1a6844b17060c9c70f4b838c8e1a6c30c8b1d069a4d3c08e85930896380413285a70b620df4163837d075e387c0f183291b452c7608e837d0d36169c2d8859f163a0b5c9599437054d221608e837d0d362c742c9934f0a6a2d0c5278c232a2a2212323c11d0b262f64632869b06fa4d3c3238a37163a2e0c08e837d0d362c742d385b10b3e36c2323c11d0d360df42d385b10b3e2c743238db185ae51441534647823a1a6c5ec859306fe2d0c323876c98cb308c1bf8a9e97b304741be85b10c6e0d725c1ca29044237b419c8aa8968b012c02782ca963b169c2d8853522c24c1c161469b823a0df49a785a70b6218dc29a86210d360b0c8b0831a8d3704741be934f05ae1a6a2f9c5f323461d52442ce2d278e0ca46d8476d95c2308c9a78539046e54ac5a1469b8b4e16c431b862118ca0c6ca6082c28c3302142c9811d269e14d430c86b10af61a6c6328e2d064e383230cc539010a08dc2c9811d269e14d4358857b0d3638b41938e0d04ca4f7a2c9d34f0c6e18842c9876d010a2b44a609283063618645c9836716691db62c9934f0c6e188416b8ad129824a0c18d94dd0c332f549a786370c420c6c58e45938a6a164c5f08619023a0df49e64619a2c218622c9c593023a0df49a785a70b6214d4358869b058645849ef45938a6a164ca038be08b2715743b6411d823a2f544428be10a6a2f645ef85610b260a843b6c76d0c332f549a785b10c6e167c3108618963b47b459a476d8eda2f522c9c535023a2f645ea8561110a2f843b68592910b04749a786370b3e14d429c8621010a1ac4568869b0af639341d183a50b261a845c18e431c3a37a4119831d052e02044df8d5f27864efa30cc2a506362b449c68b3484cb14d429c826504950e5630c804f072922065a28dd4872b169c2d8839523be186631b86188ab7156c4414647867230b219bc03b0a7214dc04a8101005d0cd6a9a94d512bd0ac613c935482fb14d429c8269049504769a78b1d02fa38bc08e8085170618dc29a85390a6e188418d8c650bbe08cc7198e00823b047431b925e823b4d3c70f8db90b4e16c431b85350c420ac46d1811d06360c748b092a303d607bc8f782c4823b0e3c1d18e0f023a033c06a8d71261a354208ed34f1c3e0cd41588da30746383c12e838f146e2e2c5be85c50c8e2d0c08e872123aa0b3a08ed34f1c3e0e8c707825d071e4a8c6c68155110a220439c86e1066e1b1c1a28e4307ce0b443d3811d00fa03cc6de51ef8c6e14e4310855b06360c74973934a866f22045be85630d8d0ac619a934f1c3e18dc29a85390c420114195814f1c02092c15e82b122c209341348d711c1e0c6c72180cf11022df49ba8563246d0cd69a78e1f0a6a14e417f8335066e47bc700824b057a0ac48b0807d04d235c47078d771c864e0c6d193c922ea36fa9e4c08b03924f9c2af838f153d4e0e07f8dbca3df4d3c70f833705fe14e41958da323de36f403e815f046a503a8f7c2ff269e387c29a85390a6e03fca0793d1046a38ce72180810a860f847194dbd827e06cc0f581e503de36fc6eb8d71019a3a0436b86f9040a04949fe4db9809a013ca92417d82fa18dc5c1925f1b3730bc5c58b4306e2263a617cd9b06ee0da46174d9b942e0dac4d94d358c6e497c225d1ef185e112c5c54593a69e164a5c1d34f0a6a14e404286b1046e15ec34d85939c9a0e8c9ef417da69e18dc310831b170614d4310934f0c6e0c6c8b085a70b6214e42c994c10bbe05f46cd836d0586348c51483a5270634d26cdc621269e18dc18d85390bbe)) (q (ReplayFast.packedGroup 6 0x102c4df40619ca200046c786290c6a18dc31085251ca650a434c80608113059c01d804d01fe02740f180e10415018624184f68003018400080f91aaa02246ee93ef292614a472840898112169c2d883a501f64a1c9e982c281f70e9407c8d550072022408985a70c6a16c431b85390a6e03ec02780ab058e02340f192ec81f7022469140f980c200040d58e308157169c2d893d3250e07840ef82c681130eb403080011bba069c718406181563884089825d04b238443238df28003018472880ab1c4205540008da501ea081408c86e301121c1c0b6408981ea011472880ab1c42055401985350a6e1b7437186e70d920f9c39183eb1c9e0f8c24b8135065605f4701400180c239440558e2102aa00cc026808901f21b8c11480fb1ae6010c3618703047a37cc1828b7b0232370c07980110446090c6aa829500023842121c5390a6e00e432a423d80c239441148033011202ac710815501f635cc02186c30d9e03e4371804d0226169c2d885390a6e00f4323823d05fe0464079800b01ee00bc6e1808f1aaa02a4147917b058908f605581130c8e38440218e2102aa00cc29c93d1046e396414793fe81f703e4371804d015638840aa823d1be600f46e38dc301ee03ec08c423d81f21b8c11e8e1100c239441148089009a02ac710815500660c145bd81191b8600140088dc70d8600e43818d55052a088a11ec04d015638840aa81130c8e37cc1828b7b0232370c0798bd91b8d08a606e80db1a6a384207cc0611ca21c1c07c816d81ba03441218e111ae60acc70140f9806601847288089015638840aa86c9008e380c0558e2101f20c8c6f983050fed03e608986370a6a18848b0831e81130f9c1fb83eb110a394a030c0ab02da01846e180f7015638840aa820502321b7c37d80891bba03e470880d9288503e605581130c8e01846e180f71c42055410281190dca1cf4371870701f214d41a282a104ca3964a848607044f15ac5bf4089875a089c6f980611b8603dc0558e2102aa081408c86e30da638441148d55052a0222114d49d044e37cc0308dc301ee02ac7108155040a0464372873d0dc61c1c07c8535051e08a49748e03130e08f40be8e58847b02ac710815528d5089e0308dc301ee02ac7108155040a0464372873d0226191c1918e111c0645cc19383a51c89022604480d50151081605580fb1c4101860558e2101f602ac08986370c42018418f94931c4200046f98d550b62167c70882a7052a2582030c0611bba524c6aa82050156388407c8155006614d429c822727a208dc1918e59051e380c6c880470d86261c2b18984840b03541d68e1080c302ac71081550226018406c80d3019a38446aa8d730c8e00e40258dc71aee369411e81c1117d01860558e2101f2018407dc3031c6103e629a824d04c2097472c8e110c0a15fa030c0ab1c42055407c8205038e39140d980fb0da21c8412783a30156044c31b8621063e37cc71081551c220b3c03094db1aa9018601982950152364442b800d00c21b0a167c5b10b3e524c153424f8156044c29c86471c22089c11b828f059d089e055816d822618dc310831c81f702ac71081550e721b841a28119023e131407a8e532652369207cc0ab1c4234f429786fd02da37cc07d82ff01f103ee0558e210226191c708825d02aa00cc29a85390a6e4f4411a8e5901024c9c6dc40f981563884089852f1a7a05b46f986471c22097437e87390df61b7c0aa80330232047c1a28341000a03d407d80f90cc2190c3638da50f6e131c58e87c30ced05b637e87390df61c0c36f815500660964182949502320d141a08005002203ec07c86610c861b1c11182270d9617243c883d4815714d4055824f1c220eac6ee815302da1ba437e839f22c63962374c0d9040a0e840e38e44873f093c708825f0756377406c81530eda00cc6d886c6849f093c374816d82da02ac0d294931aa9093e0b6839f0dbe14e41278d550072023c9738df31c620c1c1d38ddd02a6046407980f5235201346d2424f873e1b3c12787a31ae6021c054828f298237cc14c8e308f471e8c0b6839f0dbe012c04a83a71bba054c08c80f301ea46a46d28bd980e207a409f424f81a61ba20b6cbd91bba0e7c3678dc302da35540cf824f074e3842127c0d5049e505a5eccdc302a631920b6cdc302da2f623b6c0470ed905b61d38e1102da319671880f7073e1b7c0d0811905fe0c1c9dc8df282db05b405580eb00720e7c38181570296394c6d2840b22ee4784701826d1be638c4149837a97b3370c07b839f0dbe37749f7815302321e8e17f93b91be60c1c718476daa0a380a055c39f0e0600cca828e03008e090c0558e1104a20eac6ee81531ca231943d19236849f14e41478295260a37ca055c6e917b235cc6d18d55010e0e7c38195051c06090c02387a31ca21b3c01981530eda06946f980ab049e1b1c36c8dbd038636826dec4310179368e29c92e71be65414701839f0e061b7c718830706f60a3c9d1808f1b8603dc0d0811902a61ba25ecc39f0e06541470182430dbe012c6d18df3074e37740a98bd9007202348d480f31c620c1c0d3811897b35414701839f0e06090c6d18df31aaa2f647184da3809609c41cf86cf0a7200f49dc823325ce0bfc1478d551c6206ac6c894170296370c6e38da497b30a641bd42439ca214e406e80d101ae) (ReplayFast.packedGroup 6 0x18a431a85b10c6e14d46a282230076057c6a88363149e0d3c6a981ef286a12c40c981bb04d62a64112c53b1a91088e06981190b26033469f93f91a8a35040cc82b31a9618146af85b10c6e18846a883630446008c1128d5303de490c323831b1aee06ec4a342258a6a0d3c52785430d86355a111c2b31a9618146af804b0a6a0ad46a9834f03721ff4527894b2352150c09e80fb1aad04662c980db00b6000429a853900724b9c36e83371bea012c04682b31c6a46a470480f3044a14ec735824306f6088c11482b50232364c72386e5060e1cf43898e250ec239921bdc53925ce37d49da8d9306f60a3ca4b422381b61b746d48593066e0acc7048e350b6218dc6e28363033a0ad41118e468487036c36e85390b264b9c6fa833705663824107804b007202348d480f300b6017438087070dc604646d493390dda0cac723839d1c49046671a80390231089606d85390b264b9c36e8df5066e0acc704820f009600e404691a901e638d402d86e91c8e089438087070dc61bb46d48119848608a49fe8d93060e0462376c05d065a4ce2112c20f00ba089414793a28dd3164c1ce86dd01b6164c19b82b31c1238d429c92e71bea016c712830125fe1c0c39b8713056a391a36ec59304ca033436e86e90d8635d400085930c0a35f429c92e71ad214ec6b58543075235e46be85351ade19d468f46e988164ef2099c05b00be04ca370c2d7292d1b0e29a853719e51816206860482671b0c09946df8e2204c2361c6ed0ea60f5a2c9c0d901b6164c3618e150dbb023498440ff849a097c12d86de800303fc29480010dba54743fc8e668dbf16c42cf853928ee37aa36ec0ff0002547473240898a6a0222369c2e50c1108a60268228861b193c18646c381b2034c6a646438092011c702452f87da397a1f1c1591c4d0cde06d8d64844f2f5c2af8bd081ff000429783e301fe089c070804b007e14e429b864326ca1b0c19b80c5005d190e32180e1041618a42d786350a6a13a40f381e303be12d43e2857f075618dc2d8835d0da627ac6778c0f02f63722369d3e51ce51b464cb83571351089e29780ff07c60004113951d0ca9089e1d583ad007e14dc66186370c420c741e78d7702da089c6cc43cf8b62167c29c8235046e4a1c34d82a8844f390c70e85b10b3e0a946fd940b0526357c0d5896082db14d43a4822702d903fe1f1852f01fe00041e78d7b0ff254746bc8d611afa169c31b859f0c420eb41d58d71063a18246b7830317090f3e1e78d7a87c70f8c00046cb9bb2373c1598dd1041e03cc6c185b10c6e18846ce832d2672375c190835d0dba1c04183837b02320db459446c984ea45f234dc5390a6e012c046802f066f18d431b81e303be04420b6c53517021d2207fc0ff0a6a00048c4816d066d19a63ff881b06ae1fea1fbc08727cd09ce2168d5682db547400040ff81fe19a400083f7081214d42c080b90b4e16c4139816c87ef0fdc7308535139e27342b089d28cd30004334869b0b4e02e42d883a50d92099416546c98172169c2d882c68237052c08d46c38c86082a302c5350c091a6e29b93cb1bc1181630287c68cd303fc217866900020f4c29b93690a6a273c4e685a70b3e37a4698855f13a20994304466981fe00041f189b5085e195421d89d087db39bc24f8dac87ab2cdc5ab836f156505b613482c481ff00041ea80ff1b66379429b8cc31b0606846eb40ff87aa00040b680ff07da1224a3c9413017251a48a543ed87da19a40d0819f1aa119a66a081a31b190fb66a2800101fe0f3c6c081ab1b7d0f3e29b8cc281ff02e401f8535231245e40368409080e0f3c04e80f301fe02041d693d31bfa0fb46e446558b4e167ca3843ed8086397c6ae8e6f1b5a00c406583ed0392054491793d48c8714dc03f83ca82db0f540b64555a2921ea20b6c0012a3a14dc0b693651986399c2928e6e82db05b46e48d95034238fa0b6c6370c4218a431a869901ce05b21eac3d50aaa14ba2b1c3a50d55155600085370aaa0f3c1e54555800214d4a8e9189066e00043fc8535231218d431484b10ac615fc6428c870c86157c2aa8c888c8700043fc951d0a6e4da473585251ce1155629a8c87190a322c32085610aaa1ac4646457f8afe126c24e8da68aff39742508daa8ac70584962452f800254746f287f927ed090e02681070485131e0b7820a87ef0ff4a8043eb81ce082a1f1c53726d10f56000810107c612246f283d5080a03b42d7863509d24d9473785352312520472f842d0936320c22386af23d10f5608083e3091214d48c4833707a90f8ea3c807f024d0f569b286350c5214d48c484b10a7214dc7378e5f0936321c1e58081081239cc2a1839f8496382a1a2c1dd04150cde215842d1cb50b3e3148635009a014425b424f80964a9a11ec16b285508a607f91a884470d3c1968990840b120c27c40898c0215ea030c6210d41000672a80011b1e018404481012852524c0be8e531aaa35cc29380310086032c6ee816701da0eac105939f074a0eb471081dd05fe3914708815d1b4a1a6c19493ac8113018431486350c6e188434c80891aaa03ac0b6c0b7010a13ea044c0610002363c07c809f1b8601840008d8f0c5218d42d8859f1ca6149c0b68ddd011212d41d68e311c220aa40d1829712d505f6025833682db125c24d8e4f01f714d429b866881f3))) (q (q (ReplayFast.packedGroup 6 0x46f40c6414187221a6c0d980710076005c01f8075255613640a086cb08b2124430e863d06f601c403781b304161abc11283a72ad61f643c286b51032200440788150cfe200a35ac03b007207fc908922b03921ad2365c03b00e201d426c806f0366082c01c86cb03fe141448f890509863de475d819f20051b2e28288088d6b00ec01c8f631d4606ac902469b8d5a30d428589128bbb07347854593a06a0c1c82845578c72124a2aac61d0c56124a28fcfff25aa3f321e7c5010a1e20ea139cf7b2a664012135c273079e09aa1f6ce8b1ee2066c7b243cf84e60f3c1f688b3113623843578aa300e201bc03a843709b6111c1c8851f06fe2124aa38507121d147e01d803f223a44842378fac87db1abc13983cf07da135e45882d1112d0fb613983cf07da1f5c52686ad07fb227416888b487db0f3c3b983fd0ad60fb224fc49f11250fb63b983ed0722127c99b8894893f0b4445743fda262196493a43ed8cba159489843cf80e201d447d88ad0d5a1abc26d88ff11ee0fb43eb87d1227e22b447f889105e20ff431f8071002e08944318279252a0d4441b95952a8e23d40a188f10cda130c1e783291fd10ff601c803d06de473c43143ed8b7e4d4c40343cf85e219842f587310ee6548433c867b11ea1574261855711e208ecaa3832f06fe20da139d1bd04e50e9e2e285cd10c90dee03780152a8a031a19bc88b11c20ce443942b1913a21fc19c893a84e724fc4808071007601cc03a88a1254a0d2c441833904e6245c26b84c126463e6a139c8a1127e24049528883067201cc038834b07120a1c1588273007600e441093231d120d847c981dd03523dba158c8a1127e24049528883067201cc038834b071200ec00b813f10a24c8c7ca81d91eb109ce038807524be18b431c84db096909ae4508901127e0b4445c424f8b9a0ac2121c64125f509062ee8546847f140c45e422585ae5432111c27d0ba624ba02bc0cb0aaa486a02ac04f009616dc2d582ca80130024029c8390a3620d2004c51f0a42234a003c3fd263900160298009000e00140018055060e06ac02b937a826717bc1fc923681934b840bc942080c311f4243863a80b70c147d540118232016c6ce80111b5203741d68d9e8023046402d8d9d00224b6ca1b8d63019e367c172843e80bb167c030405b80220174a4e805b01920174a5486c30c5218d425d40c9844a04cc02e805b002200041df86350c6e14e4310848b044603ec7378e5f07da03249738605063639cc9f682731979032602d822500020efc3108635091604cc00880c900be167c2d882a5007218dc310823f063a0f3a11fc167281a082c9e98d22844b0214008805d041f524c31b86210c5218d40afc69909f504ce1d5805a80bf38640678d7a80bb01741d6805a80bb017402d80110072057c34d930c80bb004402d813300ba059c31b85390c42017c092815f25ce0c6a099c05b002204cc02f83a702bf4fac6b680d11c2904ce008805d81924f8a02dc0110232016c6f080d1286e359a02dc11900b636cc07e8011026604646d980110a72017c6b380cf0116374c97386051b9e099436180010232377c1d9805500ba00dc6e88d31041e1ad4386823e80b70464008805b2926378202dc0110232016c02e853901a203746b38dd300be05f497382b50d9504ce011930880bf00e429c8537049d00460af80d5048609ac11180fb0022384c6cf80d51c2e127c00083b3019635b408c8dd3019218a42d3805f02fa059c6dd820b01fa06cc0f382250265017e06a80cb1ada04646e980c900020efc31a8621092236249b389d9033e36ec0ef91fc8023057c0658119066e004413283a71b3a359c6e8832d056a3762008c33702be032c08c801105660e9c6b34011866e09ac3028243044603ec08c805b00be0174000837b074e378c6e88d311bbe0ecc24f83d928b21d7c008824086f70cdc08c83a71b390cde13586050486088c07d811904ca0cdc1d68dd50a6a378c6f48d310cea2f5a19bc265075a2202111c6290c6a088c25b4273800237dc23784c51b3235fc29d8cf884d709ac0af424382be090c135c0d70232378406a83ad1c29090e20582430d8618a431a84bb2659090e205815f01aa04640648b831ba5088e1ff93d682bf057c6ab81191a8e1b0c111422982ce082a0afcd43000218a431a83d30766057c6a080f5094212ec114824304d634fc0eb842d026509ae06491fc848708a42508001076618a431a86370c42351434c81cd026614045434229894200041d983d30232351c31485a7036604cc1398d3f03ce0896355850d0239057e6a1815f0232351c11282239ab203741d68d4c82bf057c6ac80dd1a9a04641d68d4682bf057c69f80cf1a9a18146af8d3f07a618a431a8535085a12ec6428c870abe181c644415f8232351c0b380010766350c06486290b4e05f46a280fd02be04cc286820b023a079c355415f82fa07346a2411980be000406980cd0b2604649fc8d3f0c0a0acc6af8d4b0d86355c1d9854302be350c1118d4501fa06d411283d90de24f72112c6c30942355a111c0010d86355c1d9817d1a82070425094570f51057e06981190b264fe43028d5f019a34fc1598d4b0d86355c2a182230096371c0af4223800214d401e82251245057e08c80d30b26033469f82b31a964fe43028d5f0d86355c2a1804b0002) (ReplayFast.packedGroup 6 0x172418643fd8c620ff237ec64b26e50d160b08344893f192c8cc43c98c7e1d7207bc0f7093d001614c800487330e641e446578722195a37dc0cb24351b2e1c886ca8de305e493e46ed82f249aa190c17906410c760bc831c8dd30b94a5c46138c8a184a372c1792711178626285e08dc719149b546dd8c824d6a36dc17926b91b2e13e91d6801f075c0a580f50942003c9f8468586f20dd44c7458d8d761d04175934d0b1a0d4233fc37118dd193e32892dc8c7b06dc78c460d8ce254b22cdc06900a20134036861d0c46194cad0455b8ab6214c28788ee8b2b22dc44f8357127916161ab882c8ab71434288883489af0d5c455449f834231aa18fc179063d0f5e1eb84c5097e2a321ebca7b09862a0a064c50d0a022a5a05ed14b09b101860b580610191003e36d8753017a003c1eb44778062032c35c44738d1e0bcc9c8446d881603ba1fec16b08fa03221a1c25306560d0c1e7d43d026d0e9e16b92b305824634a48439d85d20ce40394363804e00ac0ca431b82f20c6a1a9c17905ee0c82158cb89185a05e417994c906c50a4623b860d08e509ae2e982a30552084c11a423f874249ba112c015009a47ca111c32917b5046e3588ce680cb00dc20d83f100c901d61a9919480e7193c9584071822e13147db403f807e18f2037c6850b35016e18383051dad00fe180805a807b1164278403b82f2453201cc0450235005600a823f007219fc31f803b079e00f44488357115a4a942ca8876807b005401e850d111500f601d803900e201bc0398075007a1fd401e92a5007200ec1bc867f002a0d5c3fe403d802a19fc1ab803d254a1434453403d807219fc00a865b079e14c434192090fb200ec01e85cd10e20f1c3a8829110e500f68a3837506720ba4236403b847e00ec1128862807700e433f803b254a089442a87f1252e1f5c39492d110b100ee33f8015044a00ea01cc2b1007200fc111885c80771b2c42d4039856200fc460823f118a09ac45d88710c82005432d85c9007600e401e807300ea1ac418c839d0b0a0ccc2ec856b26b64dc414982951dd10e7635892a509ad09ae462823f007600f41358f81022e0e9c448426b847e201c11082ff118a08fc0388073069601c401d803d00ea136c2628f87213e0c0c84a403f802a00ec01e82b107fa127c1e3822304d621a444d855b254a22cc18c8381007e0db440c403f807200f401f909b22063b841ce87d28ab721f435e881884d7088c1fe83c700e200ec01e803f00e609ac42c82d110b64a941a5885506723e5c848830721d509ae1fe801504d60f1c01c803f00e601d435885850ab6225a135c3fd078e005401c803f00e601d4168826b254a1ac445885850ab717642b586dc84d70ff41e3801500e200e401f807300ea0d2c2ad86b10b0a21ec13585d90dbb539c77a8297221d156e01e803f0672156a24fc2b107fa01c403989271126127c9528223069621e44328339101e00ec01c80a7022e3a222adc22121210ff611f801511f622441ab88ad254a21dc1d3c8f3044a218c9ab86b111ed0ac611f88ff127601c403983fd254a0d2c158823f00e201d426d84fd21f10cde163918f058109ae43c856b10f508fe135867f079e00544448357114a4a94438823f1192171417483390c82398c8ca885d0fae47fc3b994b3118508fe1358015074e08fa135c67f0dba156c19b83a70d6209aa35ac49108b213ea184c33905d20c2234dc04524610cde1e7867f0ab615ac00a806f00ea110437286e30d360cdc8ff86b48dcb19fc00a850d11164a941ab88a68d370054038803d00e61b8c19b886b11ca0884218834b0562424a19bc56b002a4a343ec87d723f21ca4286869b06ea4504445833705d24eda371c50d10e5156e36e80150cfe0f3c112850d11aa21841d388e50ab634840bc822110e51b7628180148d970d5c42c46b5844624d234dc8dd23fe218233fc0150a1a23822adc65b007600fc31f928d0fae1dcc33b873b097a124422c84570a0624121e7c0150a1a235a135c91d0ad6246a00ac26b002a232c1358015079e24dc03980750b0a24fc33f855b05fe24fc038803b007a01cc450834b0672425c31ecf9f060e43ca2adc07300ea0f3c31e85850d3609ac00a893f1252190449b85c10cfe01bc01c855b0f9247e43c295cf0892088c21d8efb10da0a542fb469b84d6005434d893e8c7b18f41358015079e24dc49f89410c7e19fc8b287d70ee6156c34dc6611141156e4418179007600fc33b8679097a0ccc24886390ab518f61358015079e24dc49f89410c7e19fc8b287d70ee618f233fc07100de01cc03a856b23b918f61358015127e1fac45043cf84d60054465826b002a0f3c35889408b2b0ba419c8e62874f116401d803f0ca60e9a1e7c26b002a523c49f928d0fb21d9c47591c71041005e1109380802b005422b8017079e234427f88d4879f005431580172a8a0f3a0a0c4c30cbe19ea00ac141002e0054038803b007e01d424884d92a8e0f3c41941418d5a050400a861d2a8a2124419883f0b8a499c3ec87850b2a1abc42240178d5a050400a803b007e116433f801709222124419863d0fda20c48b2883f0b961f643b38785238e165441391ff108919fe0388075186a13621d3c4f30925050600a884d11ca551c2838912802f00ec01f84592a8a18742484015802a005c0d9814106f7)) (q (ReplayFast.packedGroup 6 0x19f65ba84ff16d90f461e88eb720b606ac7b943d18cfa069c1e84799887610c44e8478b967a0e04598478793f226ac1c089988f070a643bdc53b0ca11dc6961876b887610dc5f14765a13a0a54771472d852a3b92037c36d00dd145639685110a291cb654885090a062a1a395c5a50b3a2d12393c037006a00c476146bd8dea1af238cc50f0a16323a37bc511262d1bce8f491e48db71434281851114d91b1ea11942703291af605385cf19f501be13c85cf00dd1ade84c90e9060a3e8233ec8a31f4119de17a82328ca3194458b850d15e119463288a230a1e2bc2328c6af0d5a2c54589863f2ad61f643c287b116222b945788e3d161d193e20b87b88a8b18ec24583bf0001126632f879f0ee64ae42a284990ced02461b98ae080e34a9403886ad0122449c5ba461385f605fc1af45f7886232ca2e3c6410eb21dcc29f8679043e0ccc18d4541887610dc61f45238502453a277cedb0352415a260ca110876271a224cb2108762bb220fd0ed220a0c9c85c43d19ee606a474643c38672198433d429183563aca101c5c1087617da048c0910403174c148411b85ae46b2048c0710d5a08040488d151a3627e41b9811b0d62345a048c2010d5a080c0488d2b0672198432286ad14060dcc1e186b11a4d0f0e2e186ad18ce10ec05395290eca1dac8e187730dee05cc33d852703610246101820105fe1ab411086b1078631d450a83892742024411b93808787198419c82210dba31c45088373073a1cac3b391c719650c2e9b6842084071ab497b42018d5a2c943568ad10d5a2c5c35682010d622c82100d4b30f921e1438c8af8823715ac4fe879b0e5a0e745e540718afa080403885d304061a82038c6b102361ab403889e319ba339c5808ce906e6184c19c8bb880e31ab410086b102360bfc038828724be1adc31286a10b4616ec98c830a80e30bfc4bb8b21162e2c9443781170ad61db40c38a0d145201c47dc81ff28a605bc7bd430b9406284450a89a3044215ac19c86610cfa13043ea89ee840313cc356820102361ac434f8291189a339c21d89e31602029c1b98389012208b621f8ee284031ab41168c67045a1ab41008d2a85230e24a68420187a208b410042038c4a497a100c4c50236137435686b10892349c330833905d2045c32885c1087619ec3e487c30f961d9c3c287710e4e1afc20f864f05220c2c29683c3035207fc10182011a5e455c29185750f0624ac36344498d5a2f521e8c22d0d5a280a116c6ad045a271c35686b11422472450a422d8d5a08b45d08c750cc213141e886b118e10f468a18c3e845b046c08b84f305fe1ab41a683c7045a0a048ae86b70d6220c40ff8799154610ec21f8fb31eee452c1e842b1872a1e3c9a8422d82361af435886ad09e620ca08dc4490d5a08b408d92a516c108b635881ad869a11c208dc6ad02364a945c4411b8d5a1dec8e48a03035a457408d41ad8ef61ab421d84c5254a221c56181ad0a5a07fc2a08a36835b1e2c3b391c716b1046e14084ef0ef6112435686b1106207fc08d8b7d19ba349c69582f323064a8421d84c5047e0e8c0b9852d0de2453c3c38113013e1bcc0d6411b8d3e112435686b10ef6171c1588b611206046c9548ce90db608b421d821f0baa1e3cae742b1889207fc3bd86b1069a0ac43ccd1c908e10ac614086ad069a2e2415882f323064a8410f823f074605cc53286f1229e1e64089809f0dea06b2277c4490d5a1ac43bd84ef106641dc5b08b8716fa47245c4483396022c5c59091c9164913be22486ad0ef61ac441881ff051e029c2778ebd2806531c3b64831953e2a1455491c9154d13be35692db22960e941e8947d1de62d841e38b7c88931dec35684590f9a1ac4279937f0b4613bc0c394c7254a263c5618b8716fa2e2451b80a7087615ac0ff8eff1df23af407684488ef71ab49528b488db70bcc18d86db07420622375c373051e40dc96d93808dbf174c36f949d0d3e445236fc69f1dcd1b6627990768b1b01fc940427584de09d418f42718b8210ec3bd413384e209b415140bb86d61632006c25f0265002e12886eb0db202ec005800d0dbd134e0b5848509a5209e1ff94889043194c2484449881a112233ec64126fa19f240cd5170be120569f692db1d25203e1048207010508c609280290461202605a80b700464afa20fc031006e107a403c08f0319110e20284428a830e2c3e94193832615043568930883f10ec20f4541806a00dc2a08920832724cc28688d88263072c0a78329026250f48b94015802a064a401c01529dd162e00a858a8f7300543dc4801802a33aa3bfc0150efd1ff600a91d889db005427647fb802a549a3fcc01527291fd600a915a8fe30054a5f44b9802a12e23f6c01529bd1f4e00a93968f8f00548da47c5802a47823e0c01529151eee00a94868f6f00548af47a3802a4eea141c01505051e4600a92f088c3005423042dd802a0b7204ec01501391db600a91328ebf00548db475d802a46a23a9c0150f751d4600a91768e9300548b4402f802a00ba041c01501051cde347868d03211cc600a85d105051c8e14b87e08e430a5c1498ec48e232b5457b837112d11c3631a95d100011b8e3f586e30f811c1e345955c8e0718d431586310c46564a098c14f0261038e0718ce2817b05bc05e47018c7234a22e4c5c72a6109ee320827a861b) (ReplayFast.packedGroup 6 0x2962115c22b063d2276861832921a5226e0ac814d1eb10e6e1cd81f8909314f44244897a5ea4abc79c48958f2a15ac40848939e52075c7e340cd81a6033473d45f38b7e18fc2f9489185ea0bdc3e087ed0779222e21d8ae29113079425d41bd9eee3d740de8f049077053c41d48878b6e0ef233ec1530cf9025e1448097058904c67cc81311eb922160678f309107160c2f3808291033a7c14b8fe690ff08648b0832090fb19c48b046cf809e1b3a439c56b0abe2c6a437c2950ca11dee14a877a8f37033c06a8e788777494c1ef83bb09251b3e3e0802f04220c8233ec15702963f4a2d0c14d02b63d7a1fdc1bd03863fca098cf6701fa3eb2054c3fb283d000e3678003015103f607e8130823f055499f811e88971a24346844b0b4213ec6f345a18d1a1a2427d85a08c63142427f89f88c3f1e6c33e45a98f524b5c83445a18a5239a2225d1e708961a3434484fb1c81112e34586890d6618cc30f86310c4e451443983ad10de0eac18e868b0b6a16a42d0868f0d12182443e93e904de0a94225868d0d1e21ea43ec633063a1a3434585b50b421a3c34482a9089621ee281850d10ef4c2c64b461f8c3e0eb4951886f10e618c4313914507561a2c31985a90b421a2410484af01060c6c137887690df1a2c2d485a10d1221bc43bc6090d6521be3188627081e100c258461f90ee189c31884bb096a1004439849710de0eb41d283ab0c3e21ec24284da90f736bc7158e4b1c36395c022814f04ba076419480dd28ce492a30fc6310c4e12d425d840110e6187c26d8007092521e602280dd246121de346868909f521ce318862702c205bc25a48718a0a326a437c68d0d161a3c34488710a02143460d8d1d10de27e2438c68d0d1e21c42818ba717ea0e041d28e4890e31a2c3478c010d1232e44eb886f86e238da436cebb0346400a432c86510da097c12890b490db2194856825521892196129826104ba42ba42ec25504c240ea42dd03f04a6416242cc303060e423a429c801081e495a111c14b0652088ca1e8340908b4a6c017481f85f61c0239fc1b903521cfa3cacaa30f0f10ec21b8c3a8dc74e841c593408a6714cc2b286e28df7140c038467b886e2e522eec6ad146227e21f6c1a103463a0a0dcd20507d906de7e08fff037a3c8a0dac1b5039e06e40e58f0a836b147c0db81b51e2514f60dd85318a6207442ee45319e3a075c7dd4343829e0d0a007c42d001d13061ab8a10862b19ec3588315098226741ab8aa289830c54358821f014a130433d831506ae1bec3f3853d12e609e434389ff138614c42ec879513a51bee18a867b014a4ebc3ab899e8a7b029433d821f0d6214f418a46f98a06279229ec4c106ae27fc1ab8aa30eae1f9c2e989c323f229944f0937f259513064ce899b133e4ebc320856b0b7a482a18ac3150d5a268a18ac3150d5a285218ac6f90d3e174c31686b10b3a14f42dd867b05a20c5435686390c4a28444f184c11406282c24986410bae0efc15846f98cf60b4435689e326fe1b0657e89f88a2726c435685128cf70bcc28982f310ba269c1c9850f1295029605282f30cf626a4316850910b119ee17980a510b6551c289c9b3067714344d340a58c5a216caa280a485b72654283899680eb16fc03a429d89fe141c4e54123932a265c2898998814b0294432838105e6285416889e30c72277450b8afd0f0e4dfc27985a309d10296052886507020df414d812312ed0a6e2e894d0824721941c08a1505a2278c3588a170c7e07f417982e704f2534c2e6869506aa1f643ed81730ece1afc179884502460efc8ce89d6824720941798845024610c44eb41238a5a12f43e384fb10a50296432838106fa02944bb94d10ba2174c35940a585e621144328381142a0b444f1866110b61a1c0d9828f04f2173c33d8a170d62130443794e1053610fc1d486b1051e209417a81230b9e207c411885b0366029414e833a82470b6c1f382dd024608cc18c433b8d82415c7988eb906760cf493646c191f23cf476d86fb05321b5c84986f9062a496c7cc429d859a284415989d70bb61f9420987ab0d82388c1938e06814b029476d8eb9064e033476682b31cf90a6e35884c11422285416889e3103e208c412886d059a173c13c82030f5a1c5414e829b014a087c1d4831902460b741f3843f20c223e4876486f8d62284450a837d075e0ccc436886f0f5e1dcc33c8641140521be3588cc9142121b62b58a028cf70bcc42288650702285416889e30cc20df431c862d0c4a1a4431f928d0fae1dcc43683af06660c4c33d8679097a1574248800724ae4aea436c2df0d6521ae1d382a301be4c6a432c9a310c314344ca485b90b62184432838310d30dfc4d1486592be0e044a448638d5e2562430c37d10bb18b466f485b85e618b44a58991070a216693a89b28e0b0654382802e8fff1ffc1b7881c90af0c4c8b84709a27e44e417883810e11215622b84cd092100560258014801f032c00748538c4a18e4245485180664c92364c05108061b22426c5071305212678f8ffb037a3ef210cc219049521164c989c70702269241fc12d241e06d40de8f24907705540ac8f56906f0cd452b48339066140c2848b0290672c3427f8b0a906315bc0ca46118c2212da3e5c04f04d2020a3dcc78504e11e7e835863b24ba06523b2c7210ec91e6e281850916c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c3a787390e1e155447884ef11ae06fc1a04555a22e44447f3933b217106de2f68795087610dc61b8c211879047e45585ed262601840b780bd07560e941d6944b0d5a047c0f1851e823f4cb49288407115602f425e855508f213ec08f91b30a3d047e23484f10b561aac11c81b70cb222ec45188f90eca227486580db023d22ee3f481c3007e22c22aac5552a891c3645d870c927f0ebc06991cd056600940da94a1114625e233bc677063921169d08613108919de33b8318927b41f488a81a91df124ee816911503463be249bc0fd219d24d60d0900492671f0418e4931a74e07d2497d16104320c6a183c8f3060e0c0c842492b8656002a44ac16b26410ee620383b890bb20fc7e2406180c2134212dc85d112a421412d90c49253484c7b4819b1d290f7e1d086aa80c30b241ef931b07be018416480b3012611e4278892a87bf018423c84810bda24a48b39337125e0d6499b92510726542c1ef924e925f0184494933708f21ab427d83a3123e13c2495c6ad09f51cfe7bb83ed83563ae20dcc73f03720fb4aa78f6292530b5c47548fb9d2e3ba40d28faa91e3069c0d48e9091d70a8c8b0865691af0da41bb8b90916317b40e1879511f62042455c081266507be0f79288909306a4756454ba0ca3af40d1900487773a840d28f608557284c4d7836b1315036e7c781a12019003e06d8f8f1e723b4486f800f1fbd089e2cf85b10555048e75c81a32001023648981b5024501861dd848702d650c434582d7059208f4a2584d900da0204928854b07560e943658849285e018404680b280c308f463685ed097a0a8c082821f00c2458432c88ab11ae070c0da8226915722ac47d8795225d22ae458881111e1152e2a5884911d621ae1c981f4909347f41c9865722c221aa2a5c84922ea04044558393071a1ff2082c59f0b620aa2030c16b020a152c0304927a1063bfc0d4911a915707e493287fc910b244c0da82da877717b416482d7110a494492784d907760f7c03e8179004e00b411a80b30545221616b85ed05924f8499a888502de05944559437124522ae491931b109122162f6933505ae0b249f084d9080e15544429437123a1aac49181e70179226e44d8926910b136420385550aae17b499a82d705924f84494931b110a02f41d583a5063a07ec35588d5292122162f682c926364cd4495884983e6240c4248885115524ae944839303ed24a62f693e1123a158c4914927922644ba45fc8bf1155248e48d8913113622ac83f49219f4a066480c427b92ae25544a8894f04f6256a48fc5a3251524762ce95769237247448d8f7a923b53fc0d481a71d29246e5bc8ebc922f419c7be81ab1d7d243e2b5856518bd226e2f6890e82ab226c0aa49138bda1e6421b89b4921f27ec50343e588020f92482c16b2471240e29888852105240699b85eb2b1523fea1c81f891f716f4406c64126fa203247ccab70ca22afc55d827b156523de2ec8cac91eb0b04163804f0b6e0a1414488d891e323c489248f3a10e43041828f8c91e343f41948ff891d7031c32b80250495227644e8fde91cb518c7ee48e19fc243a419690b091bb10dc44743ef9f4a444488b8fe71e823b8c1f7800e915b427488b853b221911ee23d88ad07951e262f687890ad62dda08fcf8f2196430c181811e91b300bc3af83bc91af15ac2b28cf509fe344230cc1c30c321fa246ac16509b20204a4d8234918b14a42c9c5931ed63dbc1808f709147228c4628fa5060a4272468c1652871232e798842d20f1228e462830306023e1220fc41f21da3e9484e911704c2228a3aac5bf270e1d52464d057060a40e23aac64b0ea923168498f99060e43b245cc033006e00c474740cd819a22e20aac1551eae053c7b748c388762b1a460c049008a3fd245fc1f301a622123f4c4370fd122f62b58b1a836f17b42bd81b69177071c0e08ff2836f22540db90c510bb225442e40cd81b2033245cc0cd01ba035475c48b7806600d40188e84916b009ca8344538386114c0da855f0ad62f5a455c529225d212629e8849115617bc44b48b3a6ee5214328489380020a8c6a68e0f1c3a1e0c6f5485b90b6224a386cf370e1a3f5a442c8851536159454c470d83aa41ca1fdc3fb1ea914ce310870c88a722c40da8437169e32146488ca1193a114c29941b5836a43d47f7832b217922c65e98bcd18422f420dac1b51fc60c9c7ed41b586520cb485940d381a606d2442c56b154100e64428f77209241fc12f80388aaf18942ab48af84ba094481d48ad8a6e480a455c1c51e4d229eaa2930c912f06ec44b48a5838a3c2244bc1c11f85147e99b85eb247d06d628f81b51e3a07547dd447788ee3dda442c885112d226e0a9889a90b7071442d48a3860a047a442c0dd1109228604a945e912b097c12b825d10ca425a06dc89501b5217642e88658646219244ac3f107f2437242ec25904c2423236bc2930ca111de7b685ef1ef902fe23b86d7017d00e683a80391fa115b6022856c8b27164c1818305206d216e0e08f0c8aeb0a1413e82328adb010c78545678072159c0218f148acf00cc6c340a984c202a20e1c5ed112905560aa815302963f220dfc85d10b506de2ba856d0ace347a06dd0e507ea4362069c1b5036e070c0df8f08819b033406980db1da1033675880d72091032e0668f2901963ac244fc43b086e) (ReplayFast.packedGroup 6 0x2af456d8373167924d649a8aa28da31b444f549fb942e1a144bb49dd86d22ffa4eccc2f16860dc45c5478180f61e024d5c5410bed26a64d48ed3053242224d4c29705263b1a158c5d70561267e776911f22521e0c85340a982ba02a24cec287071251d24cdc50d1391265e20283ff0779092612482c493070de4557497b86de0dd44bd497997da2b3c639466593621994509476da6d24f2c30446cd830e1db2226c44d0d9925ae14a90368ae315c46638953898612fc6744949a2c20b024a3d11920ca14ac88a49419282149c294912c92834204292907c927f01fc98a493b820255fa2ffc5fb0bfd24d69758ce6925729e48e38a2892532aa452b8a4505a22a12115c3470455245e48b8a14912305e422f88909113222435548038b6218dc401919089831304551422b85ea08aa1ddc3bb1fa913064d684c11339249e7d79021033e3bba332c665142d1e663cc89c08bef17dc6384923860a0a54558491793c626cc16889a28bff17fc2dc490f839e07547e243558b9a0d52482c40f081618221aac27906a9240e68c8bc91a3923ee00083f507d2398247cc5af0f4644f2479c8f30a0a143c64a48f3952a140453948d7804a565a46aca61086229ca460cc1507022f1241fc83f29f122fe2df948326bd22ee0e88f2e916306ec6e640579dd63d247d680571fdd22464488a9c8fdb1fb4a0048a593ae274c4d38357132914f63ad83d88a6314f429881c11149226eac684f8912f502c05881fa910b11fcaa8487383ae015a438c0b3012644f2424c8491b6a074c6ed486b8cba254a432c94f0a22275a32ec5050a2227e2064c0c90db629e2121c65d0485217679594fc8a7b05cc29e47198a221c620a5c14b2685114e073845287d7059c1f545a182a616821fec62b07f9162e8e9858a887309f468240dd806a10e2032c0d700c9003606e800c90b7192c8fd484d8bae47d23fdc1790ff521260dd81c71b811a9e6cb86a71bcd20fe0e081c51e311ff60dd81c51e491fc636d88708f3707e4a678107005d1e3e4b9896506ae258a3afc27b085613ba3a7c61d2a951d2e9f984ba8e73219412d470f895607e2386c70d13ae140c4e5470d8a0214344fc453f8f1e14fa37cc051005e1d7c1db84928cd319a44124477921e11da2cec59d0b4a0b0a353c1991b9518c6353863113dd1a9e31886f88c7b18f43538f7b033a3da2353c63d034e24d231ecfa920ca066480e431586320c5418e461985260a5c757421ba84a0bf410d82a48adf525c48d45678b7a170c32845558c264a74092454b8cee08e2277cf071cfe067c7924487a2a2498c1b0447d88fa06ec0e08fc488fb40140e68fd488f33a8c0e68e9a88ef1d2c6314453a7c64cf21f2c3e522550f5687383d51da910b67589033208e410c3c1904e885303b49f0441f89f600f427e41b7836e54421fdc8730ca103666108a708197036406543ed87da53dca7e43ed9e5606a40d381c51ce90f962168f5287ab433c845878321b50c1e18388f2879b448c87d83291fed034606b80dd01a239ea17cc2f9005d0836106906c868340bc793842920510c1e1838f8b06023dfa06cc0d90f350c7e0d58ea885b7067c0d08ee684e724a413942ab90ba20fc31e920e84f73ed477c819f2059083677581a51f59018610680611d0e06a47c6420da0863ac40d58f6c836f07140e08f1a817f52f41e6408d829e24aa030c1a5034e3b3a007c4d1001e018416480b6801f02fc05e808d0d1617b4989800f08fa120c0b58121298a136403692750c5a18a435386a9041a1ff40de8913036e225c80081d320d908361ae85a527420d7c3f890fe837b152c0de8ee7033640720dec19d1091003e3de83e50bda4c4c05f80bd011a0bfc23482c9266a0834155847904f605c41d484d907ce1ab41d084fb25120b6c48981b7001e47f401cd22509e1003e0668039001e0fec0de815304be159a16dc1b9037e47f416d83ef11e20fb423b427b84f6023216dc89f0bde216a155c5ed266a4c4c05f80bd124509ee18e862d24e908c68b08219063d0836030808d1156101c26c81710ced02fe106816b090617b498982c91156512c400858f017e0eac44d8927038624f205fc20d072605ac04684830bda4c4c25e80bf075e50c40fc9275056619649b0821f116206d449e82da817f0e4c0468061075a02fc9b09544817f22ac05f420d811a018445583930cee0ea4aa2862d064202fe11982131201023605f816b11560d2c05f84af08fa121c0b581250206459ca258483047a023401182c9018e02f403088ab046245d4481868b097a22fc3548905278a186444b827a811b02fc257816b22ea21ac05f806102d622ac118944b22ea120ca1785ed262611f424381250206459c01484af097a0eac1d286ad0c2648841258453011a24ec85587e922020c0488d41bf91f6245a05fc391017d047e4c6897b06de258205fc8ab289e4cdc1f285ed266a047c164931300c21a8c35683af24ea46f4315820d037e02fc48981b7127e47f41f78f0f0e1a06f415583030aca261a0dbc9510a0e253a05fc155097a246c0dc847f23fa06dc1f788c111e213bc79890751d7241fc4658261017d083699b88ab08d2059446a8143287200a40dc824b1226107c451884d07a906fea6783e503ea07e42b782b3110a05540d984bd12360f4423f84fb03021c1410681b7036a)) (q (ReplayFast.packedGroup 6 0x2356a6382e3263522fe047835d0329222e25793b10969066678181991e4121ce095812925c22baa40ac5270a4a41823f4c3050ca214ec7d147e5a74248723e4cb0316ad090e5b88b6f04862dca23dc65308f51ee67d38305213d1ebe80890e9154243ca3aac4bb251e20023a2cf3b1fc221cc7c946fd8fd22d1a341c19f1f51002e79d8fe1001642c2305cf8d1d9e067c80545738e8a316a2afd0610a4a418a24fce6d21dd12661ff948c8147126405141938a0233b208bccef0a02322a051c0a3022e1ab4379411781461ab40c981171a1a064c08b93008327045c051855f03262d6c5a5850d00e2260a0c9c0a30d5a157c2688117093e32240c98bf3150a0da421f9113087630ca24fc1170ae6157c21f849f0a1a15c224fc11709a2444c1b48373093e45742868c12893f127c56b8187205515ce21b92ce8abf15f4051454196ba2cec1688b2e89d709e4343951a893f068c0d0819d102a41ea08bc507022d126635880a288272f941ab8b968787130c1e1411781461ab405181170d621bcc3e684f308b25584284841288731f945f14413887e30fc6598af90a82029c77c41178826045c5ac8b550c162cda08bc0a3022e142461f41178d6210fc268843919664b245518c7d17f61a0c1b48e39022d10e621d85091802254c1b491128827028c284807083270e2c051958909a24e848ae8187273a08dc35880b5087e06e41d583ad11462354396888b15e5028e20980a303262d2c5b58ae516ca2da458780750d5e2d9a03ac56500e9064e05181930a0e2d5a0c9c5070146104c0c986af16a5064e5728b51163a2d52051c4130872028c1c986af266e341c6818d0b0aca2f043f587c90f72315a051c413087212641c980a307261abc99b8cff177a4a5c3eb877315460ce49208cf681474cdc05183770bb610dc3aa85650bda0e5467c40a39a022eec1bb85db086e1d542b98909032622fc12f849f0fae1dcc3ec87850ece192c1e184c90146314224ccc8d072612643578c888933322c1bb92cd0fae1dcc99b8c870aca1fac5d244398a0e104c21c849909fe326224cc39307321abc99b8bff196232ac65a868705d6175c2b2864509321ebc138c271187910e6209864b252e1f5c3b984390d5e2cb221cc393266e4a5c3eb87730c9610e426183c318422eaa21cd2970fb21e1461d8ca904e2157c6504413882610e45a5850d16d910e620985070a122d62209c981082632342868d0e882726044fe84130a1a13ac5f94413a52e323c6098d0d0fae1ca43ec876718b210c420985cb238e1084585809f0d66174421c821f0dfa0ce45e149818a1226042848b28965b2a8c26183c317592ca6283864b252e1f5c3b98cb709860f0c5d94b1d8986308258dc6450785260e59c82d116591dbe1b8898281231dbc048460f9582183c5a04ac186e60da41bb8ade8d0b2b043428377158514fe2de853e962f02d485f80b6962b538c0ce81a91d492c4e76b94a320a12c460fa84af03712c3e31f864b16d12ba631f9196958f4b8c96692c715d12b065c58373164d13861bc8377157110562f482c685c70b8c657406f882a01bc1b684e094970db4acc461795d20d5c5634615999e0d5c5da460b86ae2caa270c60b09c1115668584551989092614282488c1f0da41b68ac089d7292c64544e18c2a183c30b84eb09c11f9661d83571729045e17581168e4b32dc7648c808e1331541ab8b9888670e0433384328b0f0d5c5d6443385e20dc4212c7090849028e2df841308661f948d2842101461c92212c5870849045e08b958096070ddc1b88b3695fb0ddc1b88b3a864b548419284988223048408849fd8de61f4e1c587d285c315ac4fe411b87161c5c08d807905c24c6c2914af18832105c02a802e8fa7061c9cc87d289d71a1c27545458c521512571d2090d2a173432845f38aca17ca567c4af09211e3691a86ee8dab0e2c3c6411ba4de046c93286d4957b0e2c94e4abba7fa375a3eec62d268d1d1e3a387dd26bd1e8e31a86290f4523fe47f81f681274c6c059809300791e8e31b87a30d310236067808c8183463c060403f807e442a55bc24505812ace0c2818109da11fc38247238e46431a558d0171f42067c76f4aa79f6206ac77845f589e617d201fc03f203d2a8679d90c121da17bc045403fa1e643447f690a3007e03f254eced71f26067c8084a999446125254bc68d0b4616aca764a959ffa07347e54a91941e3ffc0ec8fba950f3cb40e88ffc950b31e42628c8a90ff099c43f834a94f7168433e8f7881ef00cc93980f694db188431a94330001243e48790c6924700cc0188e8a8a8b188431b86350a89243e76f90e922a63e844919098897f18dca608320839712fc0e5405b9d16016c76041cb9882131462a41c983963d347f881c92041072e4878f2503963c62181cfb521f60c0c88a48d58f2a13142618cc1086e31e244fc89f11a922d637888b5126521be13e93c08e47481c84c886f1dbd073e12e87228117022c0e793e694cb168c2d58608949b449485291051dd61e0c88e440988121f2a518c91d2931288e2d285ad0c11283e0e681d31f9912fe26184bf1891281e73785271bc926c6140927093531f1c18e4133875e04cc1a5472d9352427c39690cc8beb17d4a1f4975936226341b3897492e326b4507836f12e11e664898798870b0e141c1899093ff) (ReplayFast.packedGroup 6 0x2c03b8129037a18f425783a30fd207c2094c00b02524e6c03b82d70add04a60058909014604a448d84af141a45d4359807f08ae194c24583cb000e0d8c25b862d24bd04ae31c8463117d04a63708077801601dc48d81bd016345c4221407780162424058863d0d660f94094812b004601dc05943e58efa2c5a058c08f0016242435980b1298e1df465280b286870d0c1d740b18016242435980a3298e174c63680b10c3a166c3c843d3894e128a08dc11b07c90c7e1fc88788237109c2158f50801710fc00540e9a51e513a005c00b01460f4c1d194cf09ee03a426784cd05b903a607484f700160f4c1d1811b27620f4439f8909063e10dc068c0d10a0621da08dcb0b001603a427b93b10e7e0f4c1d486e30236528446286fc89ef002c07483d307462c4427b8369095e040441844f7801603a41e983a31622533c05186e3030611841b4888b0c5a48ea1e9c0e900160f4c0dc81232762112629585290a4a21b21e9c3d301d2002c48484f7074245c439f8ac302e201841e8944f26b204cc13681bf0bde23042948449170e49343758c70890f0fe49ff43d381d22c2c00580710716184c1d7923d0e7e01841b49359037e17bc281857286d32b0c39f40e98016028c1e983a301d21fa41b440e981d21b8424344f78016110e1c783ae87a70e3c051800b16161a7c058943706d10ec6292904a82a319f453d81511ead0da60fc81f7027a4802058c38b01620ebca2d84868687516c98d8486867f2c3c83143058c1e2b043b7419ba0c6066c80d427795b23f2a121c8a30a4a1ee424f4017953a090c2808540801724241d286b30d3e005c00542439712140c5b942418a1a140c98540d1926a10dc02bc7251801005ea6892da80172424359869d0412028c00b91ab03ba0c1427b801703ba081c051800b110a001c259400b8146005c0ee80570dc605fc0c1806512121acc22b83ad0a4608dc03881df23561a741d283ab1042215425e857b0016034440782770476497c8cd862d0baa50041e982410a06090a120c8a306e61e5432882410a1a140c64940d181a2143443a40d191460dcc42f843b10cd019633887ec801746ac051885508d21b8c2918237030605fc0ee81df092e15ec12d800b009e00bc1d880650dfa157c3b290ca80cb2ae445b88a3060e016c3ca8745067e0194006910e801706cc4c1827701a2203c37e8795060e002c19c88dd1131015e00b81dd23562424359869d0412028c02b8305860a0d0c156c40b05590d0e8b684b2863f230449a430588ae4f84221849080af005c0ef83a528f6015a0e1c31f06d24dbc5c9405780ae13da055d4410965015e051890907560e94359869d002e077c0ee83ad05824e94055921d06c646ac34481fd092e06cc22b879f0ce2092c04083cb07c2208425e81c313fe0c342b388f705fa015c296878b1031070e2bd890f07de1bf44d5830700b623040e185ef0e8a0c1485142fd91460dcc1b48aea811b260c292808c802f005c27b409d955e2ad455f82d11559005e00b81e3074a4e64051813d013a2424359869d0d120eb422b8343293e133423f905d0c76203c17e8361110e211217ecab705f90d0e48486b30146115c00b84af0d3a0e94248834306be001c8bf4343841224243598017095e1a7405184570922110c0f183a5075a0eacacf82c1274a2c7406dc30d01b6228c390855e861b216437e4017802e13da01fc03f1509005e8e189090d661a7c1d294d1002e11fc48483a52732028c266880f08524ec425e83ab075a024437e885915621bf442c860b13561dc41a1838104de23044c088c281232a84098830d01210d0e3ca86fd1356216432d860b007e230410f85670bde2034408430d95420dcc098401781460e9448486b30d3e07ec22b869d096a18b41af8b29022612249cf802b005253440518457096a19c425989090af6209c1d583ad074a08dc1f080810496005c18686fd03862164391430d874a0eac0518497036606d418688f10a062cba186cfe72172444c87691170cea0d0a0e1c7950dfa1dc41ab885905d623040e18811061a230a460c5031181005e4d581b517aa2e8459a801715a12ca60518457096a19c4ae084b28f23023c3c8408d811a43324fec9fd20c51e4690e8791027a0652561c52b0a52149475d81ab1ef12ae602280431e21157e5618503157114ae2af852b25f92c76550852520363b940cf8fa6961f556c80d40b1875e516c18880b08f174b4c3c5878916650c7e59a850d165504c655080db0262068418f4a9d96b2140c5a64a85953a2ac45508a8506523d6c7df819f1d392c2e48486b295e703948b648f186d20dcc562473f924223c439f4983a1da3f9c86589831e810a461488f6e86230c449374ad99eb6069474e409186d202442818ad8811b43bc7f48f43011a42ea0cdc19b1dc925ae75a896b208521661b4837315e51fa616b940a807f0c1c54e900713021fa401f430186e60da41d38af2822b21647c183011f29002e7c988e1022a002a579c9ff15d710dc56a4aa1a0323e940cf8ee29303016c14a900692433e944c09060834f069c4904a85965610dc5984123950a048c0ce81a91d512a16771901903364182188c31129612486490906093fb3e9c0d28ee49307023485c41a7930606740d38f66930740040d08f76930306947714953a1423ea2484d5470145))) (q (q (ReplayFast.packedGroup 6 0x51bc93786250c5a1be425d41318146002c00f80870156480409e8131099e04ec1a583a104ce036a09dc38f010e002c1d7820903be046a098c1f1250902ae2578a0d2736115c25981f1096a57142454087a38604c405583a50756007c00585ed036604cc09d84af03c6249c7c884ef04ba022c9f380871d5904ee00f80ab075604c409983a5001617b40518497036611d418290cf1fd63b9c884825d0652053c06a878d026d04ce878901503463b72079c9d90a0603ca098c0ab074a0824005813103c6046a098c0ab074a082400594b7112d02ae00f80ab0c79046e8ed92630929040e1d281bc81e72bf44814065962653ac03240eb88be12cc25a86710f6503a622b887280cb0a44828401f8016028c358801f040e082407584fb09fa117c03285f90bfa09a43e584090e9224149c284b30c3a2b3a032c0a300161ac427d845f09fa03ac00f83a50412081c07991ab03be07740c08185092a288c10b806501d103ce89e85b714ca507422083ff0966078c24a40f18ce254dca968579101d03ae00f83a500161ac405185e505820b0c0ef85b7227a13ea074d41d01d207c424840e9910a280206dc2c105b2502a01fd01f21a2022c7a3401f803e02ac01f40d1902a4bf2055c4af004100fe00f81b9007e007c051913d0832105c00580d10bfa1ac444d8457015647140109403090204f4a4f802f0d320854a5640b1a81601da055c0d1003e02c438b800b0c0202aa058c00b0c021ac4a0581f707160c1405840d1803e06e400f800b0d62028c01f913d09fa024c0758a6481571ac448480ab0163205419f401f8162034406d800b003e180435884fd01a200fc05187d30bda0c14074847f099e1334612935900c206cc1d78b1303d607b412e80f10f96260c1f880f281d3002c35887d3060a03a200fc00b0d6213f4068803f0146040c08d84810ba206043e9845f0d1a1e949388d4f0436084c00f83d31565046e005811b02061ac427e80d1007e139c051845f0d1a29b42ff827f026604ec09884b2827701441db87f48267028c24881f1026304ec0f581328237040c00580d11461040e00586b109fa00fc27380a30fa6117c346810302360e3ca6788f90bfe0a14559882723e104967658f89034a40f208dc00b0146117c3468a6d0bfe0e3c14283af299e1fd4a2d89970881040e068800b0d6200fc3e9830514460e3c2f282c3075e099ca2780e881e703344918061075e2c4c0f581ed10762ae491b40e9902a27f206dc4750015034601f84e70302028c346800b1b6e52d48e240ab93b21434048409d8b42054201fc00b0d6213ea00bc6852432140c270400b8016028c00b87d50b464614484803f03ba081c35991370d4207c49f9874e807f002c05180170faa16bc2d19185161600fc9cd891b226e329454b405b8a1a2eb201fc43f1281005e00b805b007e0e8c1d68b10807f027400580a300b644f42d585b7087e005c48487d3040e0eac1d2891f01a24ec435984f30772514c947854b058e078c01f89ff061a02aa068c00b0146016c89e8017013a247c1d283ab0fa616ac2db843f12121acc27993ed163a27fc18682c70586078c9d280ab85fa04c204ec05b002e02749d881b8813b016c21f8017011b1124091405b81560eb405581dd03be46ac0f0800b030e005c051845f1212081c10483ab161613cc04682ad251e514c4428801097609ac338854b00b602741868a4c80b70fbc48786fd13561dc4286805b07022e540538ac8811b2c2c34f8017256a02ac00580a3161607742598499075613cca20845f096a19c42bd87391212061c0f081df2356005c0d9808d13fe027455383fb06da0dcc3c48b3e813b15ec160830d22c2228c04e878b0e424392046c08d22c2090c487809d01a21cb4292876481a33f741838f8d04464302055c01700162c2c2798a0d01460344055846d0e7e4a3c1d183a90d3a1a7c27385292b3e533c47c868d056e1bf4387859324aa180a068c0ab00162c2c27980e9088502ae0058b0b002e13cc506843f06d1005e00580a3002e039c4388797002d024658189dd0f91005ea1b801700ef0e3c0fb4017871e2352005c00b00ee242435980a3002e4fb422b86890ca6059c092810300ba18ec338857b00521df411b913707ca46ac1d2855507560eb4079802b095e125c2ce824b01020f2c12d843f01220c341e681c281230f54393872321e23fac88a911b029e0ca418f40178156002c03b89090d660e941d683ab0412028c214801701a2115c266877d226e194c05b85a509260f2c003802d280208dc316835d06c6024406d8f9d12a61bf2068c01700ee02ac214800b12121acc1d283ad0756082410380a309b6514c947840708021d3c63680b70472034436a80db007d034648486b300ee002c05180170156081c26d84010e9e0fe200bc077015610a400589090d661a241d580a3027a07740f1905d293e129436a8017099a194c23d8492802f005c181811b01a102ae051800b12121acc26a827b01460c04055427b8146002c48486b300ee082421f83a5091a0c040f886a118da169421380b706c209ec1868b1c884f242435980770016028c246830103e20fe635083a5075a077c9d54301801624243598077087e0e941d581dd03c61b5400b83030602149488c412b83c2077409584b483e3187431184b482533b9c341901c80ef) (ReplayFast.packedGroup 6 0x5f605980850006057c0b380f9023e14e4356817d0466020429b86290c6a14d41f084b10de505f631b85b102be02cc2cf80850006059c08292db0b4e18241d2835d0d5a04741d580f90c520d2c18d816d80160cfa0afc0b30d6202cc0428153293a047c082853902be4cac119415f80020efc459889306020ee48c54153a7ee047e00186290c6a07ac4df840119c212ea082d409016503e600185af0c6a13cc1db40b3800603e405985af0c6a18dc29c862109f61e8c27892872356041411983ab063503e600180f90b3e02cc2d882a922f613ec2d885a70b5e18d408f40f9816616c42cf82a902a6000c31485a70c6e0c1c4498303052e194407c86ab07420c6c9d8815e81f302cc2d8859f0552224c18182970ca2000c2d386b30c1203e40afc0012316149ca7d41538006022427e848327ed047e278817d058902ce0018635276a18dc310862902bd000e00183ad000602cc042811f02a60b8c4498303052e18dc04282e30642062c00383ab0d5a35dc08e85111431054ea0480b2823f167c04285a70c6e14e4a4e946f07560c7411b8d77281218240b68e1d1c8637ec6cc8dcd052606840c540b3800616c42cf80b30552047c171889306060a5c31b82e3064216c40c58305074a0d7208fd45d0006188427e84fb14da1e8c26340b3800618a42d3859f041e02cc30480f78ac61aca059c0030c6e0eac18e93d104b1000e00180b301ee060c08f8085298212fc1d48d770a6a26144c3898b12c20c7c2b083ca823f02cc0c1800301ee18dc29a811f0c8e0c746bb8227130a261c4c58961131a0c7c2b082991a41047e1d4800281ef532c30293f68167000c29c92e7054218dc1908001077e14d40599497293a09ec2b483a91aee26144c3898b0fee158407b40b38006021417286290b4e001693c86b28007000401b85b10b3e047c05982a903060bf4171830711260c0c14b8651000a0fd407f83950a7617b46a48d8505aa054c38f800327b5001614b80011bf636646af92e504ae00140a98851078a1dda0c5c6510a6a25844b9896f0ac24b92059c11f03160b8c042820f0b3e169c304863701660c7419186570d65062e08f80b30c6e0c741838d770b62167c15285a7293a18240b685291cd502ce08f86290b4e167c05982e3010a083c30483df0d6502ce08f85a70b6218dc2cf82a5060e0c84a4e81190c1202cc13d8a051c8636646e688b125ca24b2059c08f0165047e04485350af616c431b859f0a720c3415481830bbe0c8416c86b10c6e14e42ef8321030616bc31a853509fa13ec53684f10ec2062c6bb811e861b022429a825904de160420793f684b316c4a2e859f054a02da07bce431bd238b46fd8d991b9a0464186825901ed0f2e6fd82998532357a00ac17100290ee614b83958a6a19441ca88bd16310c1e2d8859f054a00041df830685c718dc29c82e3046d0ede99084f0868714d4211834285c70b8c18e436983c64a8a1a5c001077e14d4a55831f1c8611dc63043438a6a3352059d45b0165093e1b7824e815f05bc2d8859f01ce02cc05b94551a26008c05782a4867f187c419836718110a9e2d8859f054e5124328431f800237bc29d8e4284a7094c13082551bfd094e71682531c1908be2d8859f054a00041df8e3f1c3239cc6fc848f0dad02be082822f2806020c057875c852f0a4c14b8d48861b054c0ac8d8a809301241598642860f373c9bb94af0ca109fe113827f00010c0e0008d511bde1dec72143018a4e38ea17ec1191ba603546a342e38a724c1216cc22700020efca558def137a25f4110896682b7056c1f18de2809301240218d74855b399c2948de4852318a431a861084ff373c6eb8d470f0637a20d4c1a91bc50576284850d11a5056e0ae815b1ba9062e2d785390a6e062c3dd41a99ab606a471d427b95764ff46d981a11b0509ae083880684d300740348126842b29d410a8a3a84cf3c040d58e7884b7150c485423986da0de452a421b80da01ac3d342178bca48fa0a5d2d7029501d631f8074842b29241ab8a78842705e43ee41f18b5a16d42d2893a83d7120c26841c3879e45ca0d2c3f10d8906761b98a3483372c548d74199833219843338aa88333290c32d8a44830732fc6a38dd70356360a0bfd07f03523bea0a8c37706f22862098c07f01020d2a095c1991e5903ce4bc8c7681e3040440340e9833621b40d4819d1d5502ae4228183005d028e22b9401100212d200bc01711c23f9419590b6810f14342818c96803f178c078929e801703a44454007800e0b7c005401791c20ca41938fd8800f002c358801f0146005c3ea955f230a002c2f681b3010e001c09880ab03be247c182813a8157007c04380a3002e461448d8007895e28349cd84b303e2001c92c40878146007c00b91850faa16bc54b879708be55841c782e2802f021c00f800b0bda242405181b3015604ac09880f302a2077c4d880170275054600f80a3010e02ac095891a82630eac48d40f39212002c095801f010e17b40d9813103be03cc09dd0f1219e3d14773825d07ed04c6051801f0156246a095c0a3010e04c409d838b06860e2c103820903ba51bc93782810c5a18e43aa812a827704c4043800b01464874900813d08c604ec1d093f50ce24ea406d4131810e028c00f813102a20e2c1d588d482a302ac0bf838b08ae023c37183af03ba)) (q (ReplayFast.packedGroup 6 0x38411442a9a4ee4b64337810a84ff09fc2559288854f1a8c4ef42a5a54604fc17b831c85430bfc0034299854624744374107820e077493b42978f1e25da064c7f101910a0e1c08b9c82a70c140a9427f8216478a0a5c14b0f5101ce1ba807284f7013490f426f88be193c89e4269937209bc62b827f000e0a0c49c8be706e209a462c839304f61abc99b869718a6315462887d90b7e175c61085650f0a14942f84283937209bc62b829717ce0dc4627828304fe140c62c83930d5e4cdc62a8c5318a22e6496685650bae30841788525256d0a5e4dc827f05234a940034283937209fc003817302f62af45f3427f94ba143c619427b84de315c31f8c5484df1ab462c8269937214442818a5d189e001c49c870917cd057e8769019219603f47f3412b82be04aa0a9c15312e9046631f938e81130cd44d98119183501260448048815f02bc1c18cd914a5099e9d3831c84cb1854601417782ee2692130c61715a507c61688ad082b305641e84001800207c2109c0010425097e00085fe84b70004a764259800254fa04bc001012d095e000958484ab0004383425380020ff2124c00119f908fe0008602846f00048e0422f800252d2113c001057d086e00086ec841f000415b41cf800241aa0e5c001095906a600092c08217000408541a180024d220cfc0010b710676000863a8317161c5fd41838b9a172c576417d94760ba4516417793260d5c4e1416d974a322c643863f2b2901be0bd806e82bf0dc41bc8adc82a305440ce8a2682a3001c0a8415b804e00b420b875282b3076413b40b381660f420a6c3790299055e2e685cb12cd054e4bd896506d62582055d3a1015505361b88a1c825730ac1b68b22823f2e6c1ab8be8823b18fc8cb87d70ee61a042eb8565064a0f2208cc177106d041636794ba81ff031c29840fb9e6607140e08f1681f3071409540f781c6031a060c0b729c201e4060403b85e600ec18e826d074208fc9d0823281eb2a540dd81c11f7d01260248a9103823f02076d3372b6a3012059c1c703b602ca060d437016a02dc1608025018102ce1338f2c815f294c1c08a428113071c5484085810a074c0e381db1e39021604288bb1ffd02160dd81c51e45017e43489b2800b0db4002405dab0e1b92024c1bb141d000e03f8002808317a41244037854610b2008c79b03ed002e1c58554800b1da435e40038102214a000c003001601b4034800509b614cc8d084970436014447d804d0022013c0208001006e0efc29a8dad1c16397c73982550766150c49283d9091e1d6c9fd86b9029e38a2005c049000a05bc00185a70b3e002c1d6805d120a18240769159010608bc1318d2280bb017c001805c80bf012431485a701ed002e0018005001614cc02485b10c6e167c29a857b28ba532c2079465098e506c137805d10061abc08e80af1c7e0aa418d9449060a1e3a005c04902de000c31485a70c6a329494784db28a6134469d88010816017444486550d6500160018e6f0c5e15140248001006e0224739800527da504c17f80111b5a01140548084800b000c73980011cde0fcc3178545009200dc6ca800508de055c005805f1aba106c73380ed0c0e0eac70c80ff27ca035447e89e10996067c24b8dc901f60d142bf405f800639cc31785451cde00046ca846f02ae00141f98049006e1e5ca1b91cb1af6010c05986070756386402f93e504be333c27f84ca8167012496d85a70b3e1b4a044c0031cde18bc2a280010166357407a8d9528260a4404481ca81eb000c0598d5d000203d4044c41b0112399a07ac0031cde000423780b31aba51743178545009218a431a89b70396067c6e48345096902ce29a857b0bda00040018e6f07e618bc2a28049006e4b6ca1b8453051e0b946bd805f1b2a386402181570fc20974042c3ab1c5101260018de5010a18bc001804904d215148d084970436014447d804d0022013c0208003000200dc6d68e0b1cbe39cc0a682550766150c29e86b880930214034806d000614cc26d8048810b021407a840b08da4ef40018d5d01ea000404280b30a6605ac07c8e7307ea379408c80371c3204149fd8e2902b2047c03c826327c2382c2f68047039e38fa08fc0030a66167c29c8537046a08cc0908282820b000c00083bf091e0a9a07cc0031bca046400080370a6a532c2bd945d081e519470c85ed28361f2c1268e291c1605640239237000600041f483f11cbe1b0c73340b38006379408c808509a2329494784970166020c20580f580060ab2059c0010006519473983f5006e14d429c814902d605c40b28d951c5236b407a82610d360cac1cf40858006281a024c2cf04360144027804d000614d47398e0b1cbe14bc12d400b8a6a310a002c5350af618bc0018545000239bc7398d9508de0d0a001c0050006169c2d883ad24450016001821b00a2013c02686290c6a14d48a291a10afe2444483890b0ac2462c698400381660eb407c811f0166000c3148637000a0214a608153075252740ad831b001603ec132804911f6094ca60827f0232000401b83a3020a071c37f8527035104160008e4d1aa637c43c18e2e800b02cc31485a702a6181c00240f9854202ce00180b3010a057c0b3817d22b203e48bd8d2281f302cc0af800302fa1ab408e816722b2200c1d5808525b6041407c86290c6e224c18d816d0605) (ReplayFast.packedGroup 6 0x10dc1a08268868b119c01740ab8c2602aa1a1c0ad13d210dc4f5834187261ab499b89ed109a279a056c50f05c5004e00980ac867f140457c433580e20cd4281850d29ca001c4e543358d5a0322195c32b0d5a30d4608850717fd0cae3578335067e10ec61a8391181e2134195433f866a30d46064335866a141c5fe43358d5e0e4432f85cb0986141c08c8bfb0aca0cae99b8a4e864b15842b28c1c839f073c403430da24a429489090f5006a02a2132c30d189a1ab46258c4904ca30c403a8c4515ca143c52d430d8a1a30c2132c26526620c32132cc49188e296c3578c4d064a140c13243258fa6104a186c511189909965da826519a60c941868c030d5e333c1958a7d06fe0e4466695bd18f50c9618683250d5a13e2195d54706690996132830d861a0cfc1958a7c861b0c349568cd2867f0a444ed430d861a276a19acae519961ab42f086af19a218fc65d8ccd0f6a31ea195c50b19750c961328cd2861b0a442888a7c860f178c2bc8247253d0c164e286ad138d0c0e1c492a505ae0e9c986829885c7253c171850d12bd0b8e356895d0d5e25644ad85bf0c7e465418186ad12ba1f648fc91bd12960dbc1718944860749d418189450d5a2574337866d12b625444ab863f24661f5c3b9873b0aca218a181c6ad12ba1abc4ac895b0b7e18fc34a87d923f20b8e4ad86af12b20b5c365930d0546255410f894d0ad6573a004c00905c50b3e00482ce84df0024137415b8012056a055c00901550c0600489a885fb002440742f9801222d216ec0090d990b5600488908597002449942c58012236213dc0090e0909c60048730846f002432741f380121dfa0dac00909d9065e00487fa82db00243fc415d80121fd2069c0090971020e00487c680db00243e0406b80124fa2034c0090f6d019e004913480ab0024230405180120b72017c009005d013e0048082809b14a4870404b8a4e137a01dc6ad15ca001caa295470c56196401d8cab190e32a42df84c3023215ac64e403ba54a175c01d8bb1196a32345ff84c300962bdc32b823b0a8e328a025c56500961eac138404b84f20db42e18687227e51fc27f87930822560c64c403ba54a17b42df803b17fa4d4c3ec87850f2a2edc650403b8b7e18fc1e48c21232a08ec26187d70cae05b45f98ba515de0bc4162401d85aa4122004c0090d5a012a004c01d001200ec02689150a0e23a2026c5e700120c1c48880090bce0c1c28388e2809700240ae89190a0e23ba01dc04f0d650076004804f121a141c46f401b886e06d2004c03b01a6002402782cb00d2019c028801d0036012c026806b00da08dc2f391d3110601540ca81f3108e212c421883d105e15940bd8341032d015602a8237801201a4033806b00da08dc425942d04f620bc1c48009046e212c034806b00ce01b4a16827b105e014400e8701247509ee0048584846f013c359803b003a006c025804d299e0e2c11b819503e508de2be832a8077013c01d823723a61aca11bc03b059601a4033820b000e05e4027806b00da08dc0f086c723061de4359423780d2019c17c820a807709ec0348067041601b426d857d05f201a416580670416001c00e806b00da0784363947d0aa200ea0c7d38727b1034e027806700da111a004c051009a034c25981b300d2019c025820b0a62483417e81b30011034e0d980690096013403680d30a62483426c91d30366156a069c06700d2082a004c00911de147448c404f809e0e94182404f803600740278237031e019c034806b01a508de1808237009e143441a88e3111e061c26b43018a2208de35782cb00d201ac033806d046e50b40ff88cf00a2012c4778441060108dea6786af036608da069c06d0d8e0e2ca67405383823cba027c3030d5e0c94165806900ce012c026806b00da013c029837d0a6250b4416884b0d4a18fc1ab87e30d2620bc35d85cd252e20a4950882a80a70c0c025804d01a620b4034806b00ce01b4357942d00a2212c1ab882f00a6207c19583650b6e00f436d404f864a0c0c357806900ce0144027804b009a01ac036833501a650b4421882d0ab2178c30686671096157442088390b8a0c3219ac32506061abc034806700a2013c025804d00d601b41be8531033250b4421884b0ab2178c306863f0aba20e457d873a8607013402581f285fb06cc26e82fd06050cae0348051009a01b426d84b2864b1ac435782cb064a250c195800712724862195c943109e148447443258d621abc2ca8942864716f45db431f8cb6569a02ac39700a90c362618118846f01a4033806b00da0e3ca16405580aa1cac11b41358dce1c2c9978134860f0c1c485807511a50c1e26185071842236a182c04f009655e20cbc04d009620d4298801d00360d340cb91d30607142c46942fd8a1e20f48e9850710710b2e165881d05fa1ab433442fd85fa1fbc8e1818710160b2c37d881c860310c446542fd85962074180807085970bf43f782cb104a0c06290880485fb0b2c412850310161f4c33442f9874a4e62165c2cb0d5e205a165c81b0bce204c2eb8691009e012c1c886570bd60b0416587f3059a0a1c3ff85f285e7172c924864885cb176c22242e3821a0be40c642d9906207d216ac52907610b3e0bc87c103390b1613c836f0e8e0d4215fd34d248e2c6a15bc98b000e28cc2878b54855b074c0e68fe48453)))) (q (q (q (ReplayFast.packedGroup 6 0x22c2598385251e08ca045d1610b3a07ec8c0882719c9015606b870c808716dc8d840418d660eac1d283ad008244f4ac6830104de16dc090936123620844021404180060eac22f818503be0e9434683ad008208dc25a84bb059e13a41fa83dd12920c62020c3ab03be0e941d6803fa6c219c44a440278652053c0e1400383c607941d682c1004e07940f181dd075a081c10481b329e24eac1d38003009e1f2c3a8824d048a098c1238041027a551c021870d000e4b6c02a887b010e0c641d680cf0d6617b409d855101021cb401f86751e76404404590c0819f0eb43589071291a15444d583f70f5d0156163808703ce1ac4a46805506da0e04040c33f161901565278771064a40bc0d18efa80872bc489e404183ca078c1d381dd29e2081c9d382130512010435786ad09b252340a982428083001c209400383ca078c1d681dd29e2081c040851f0756010400384130102147c001923f2b561c32001c4150b6a000a020c0810a3e084c02186b30d1224bc001d3ab0bd2010433883db012e000c02a84b080870204a9b8216804f0eac0f181e5075a009c160403582b600f420c802e804f04540038143004e21f49b0402782860454003802728260c7418c86390539009e0a181e5022a001c0f181dd08ae0a74013803519c20c6201ac40f074e0302013c2070412050c08a800708ae0a7418d82190f96013c1d681dd03c607941338abd05fe04b40fe84b1006a55141d383ad07c246240438027288a0f4c186899e806b001c17f824d06360b9c11d9337058e021c33083310e661afc18690f7220e43547a590a722520cf402180cf006a0a4c243852c861b0c3433a901321d2068c76c8525277a43d2186cf4f2046442c86b8043019e068c7788525277a0c32043c08721910b1e43d92f71795086622b8081099a56cc10c429d84c6458417e80032b65050e08a8007040e084a08ac1e503c607741d683ab0836050c13393a706020452133d13d0b6e16ac16341438846050a08ac3a70229050e0f28207053a050a109c21304cd045614484af274a0452211d5470e19106e0f281e3075a0b02209c3410a121f3a0a1c1430c260d02207d0211dde068c884440b88162f3c20486af17a9102e2048bd50d5a2f4c5e88cdb147e0e4c5d4933700ea2f32204c50d17510f362fc85fd033d0b4e1a48347009d09b6080835304da0c72146c0d505a50a2e2db828d05160b121c2c121090a0b120e5c02f0286072c1e6436986d2130212dc0e704b50a8610089c680bf0e1402f4019843600641674289800e0f2a113c07d00fe18042c193370d65052e0a582a10b51025e1448097044e0b1a200c451187d0e5e1cb81d903b6074c78443fd9e4a075c7e243fba61a0b02140c3fb01ce0a0498d83a506c10fee140957307f6148c35943fb923a0e34aaa926e87f3550c83143f7a22619d488b43f5a852120c0f5913d09e9081624181eb2b1a08121f9c6af01910fbe5f58bfd22aa2b7216cc1b505b1012e0258d3720dd014602883ae8327064c64a84ff1911064e283819281fb03f472542db85b640c21f4c5dd13ed0f961c082f10cce10921e5c97f079614344c743cb8d5a1abc4c682b7131225fc287807505c62b944c343bd88ca0ef21e4c3c907950f8e34289fa828b05144b843df81ae13ba0a8c00702a10c26322830887b319043df42a98d160aa21eac1e92525084e3198212800701ec00143d385461c8a1e7c0d70ebd0ac62f682b0879b01541de43cb932226841b7896287930f241b887de87932b141bc8b9083cf079c09583570a1a2ffc1bc8ad4878b1434452400b8016061c19a42fb820e0d7c17d9276822b045435b43b982f21a340d0830086d308040bb42ad814e3a9a11cc239144d079ea698ae106e22c9a0d5c2ad202e07647df41a583b2076c7884145828a0dc41b68b1e828b2b6c1bc8c26826f04fc0a284630212095207ecdcb01fa386a099cce50d65035ea1b80d68253306c2808c0081fb36bc07e8e2a81af06f41dc81330252079c1b490211f8a035c19481aa81af0f141dc80070252059c070813306d2079c0d58fc5008a0bfc7568031029e04dc250849d204e40c4413880109a640b4126902501ae069209bcfc5204206cc09b43c58772001c094813306d23f140f390210366125c0d58329026f0bfc0a781370dde1cf48b98713201e0acc80443b9825208a40de41ab87564052099c1bd074a06f41d58129078a06f41b482ff075a04cc0d583b9034624dc88443c5837a04a4003822885b73bf40d1911883573a840d18fea825306ac09482db03463a520d5cf691d5a044c04f81ab02510ee67508ed51d5a3bbc07e8edc82e305c426c41a9895606a21dbc5ed26550ece2f6858c876300b4119439f9fca075c79f4397872e07440e68f12872f3c8c0eb8fc0872b0eac18e437f88ae12d425d84cd07c10d963b9875902f2186c31c85c6840308041b289de86871ad42464201986a17b4100850706850d96356835d869608041b2835d239214344f143658afa1c321aec50d14050d2e9798a148403274c1ae88a5040225a4952897f132a4d5c4e64201869608044ea435d86961ab44ea434b93a6244c42689cf06961ef44eb434b8d461c34288834b05c50d4634581790b160774154434b8fa622921a0c6d113de0d0435789e8868327ac36889ef068202b44e443419392) (ReplayFast.packedGroup 6 0x14345d7405780aa0904002403f80ae00140bb8055007e0f2c00280570cb60e244de89932b3e1ac419c89671382088436e403fa54a001435186b1007d015e35880050d460d74a524005800a1ab43588a110d5a00141ae80808017070474c40058d62020435680710d12015c2e780a7001630a41b6827900f21a7c05780871a2e0224002817b00de001c38d8ea70baa0a7c12b821f02020d4a043c00b00f201c43568086815f01c43568c2901020a3c34482590baa01bc0438d1680f3015c03886ad001630a41b6828f00f252742fb911480f3015c03886ad001630a41b68081014e3b9a005c057051e0204053843b015e002c21f8ef9215202dc05a8079004a08ca005c43f0d3e0154040843b00ae029c05780db051e1ab40388689018a030400582590baa308c0378d14801702bc040843b00ae029c35680711dc63b141b6837318362d0c27f85051826295c1c7800b075e0c5c39f40c1810210ec02b80a7051e1ab4038805509e603f4771836d0181031634f80810876015c053828f0d5a01c402a82cd075a0ea4a70873f02463b6c771942906da3bdc2628675180e4dfc06740af810210ec02b80a7051e1ab40388055015e031408684f301fa10fc7718ed106da0eb4603873f0246131444a8ef6821b043421f8ef8821b5274a7090e2818b02bc10f80810876015c14980c481fb4b6ca63949d1012069a062c08100ae029c14786ad00e21b7c9bf80c5125207fc07e92db293a418207ec76517f23ad2062c28f01f9022604481911d4d02be03880810d5a015c02a80af019e10ec0538293051e031405b949d0f02445a067c43b014e173c10187ad0ec61c54a94842118361664a8140c5843e0a4c3b28ee90f0245aa057c56b1a2a308ca8c806e80af02bc06280cf00ad036e2e080da819f1f342e980810876170435680552b3e231c16b92b5071e087c04f80cf01b719042b5853f2b9e164418540cf9a5a345202bc081018a174c057843b0d5a01c402a8057019e19042b5853f043e231a067ccd719b9015e2ed8056818b1ab4038805515c203140f88b00818b1ab42be8b0d0d5a0cfa060cc072392308a057c6ad16421ab403885d3126a4dfc57f408789e624d2040c6ad18ce01c404086ad17dd020635686b100aa1a441828c71010e2d240038a6702ea020457680af0a323172057c0710f9a5362043cc710b7a01542b58691060a01c40438c5d29b21f342fa84f315da05cc13c836d174219843c983650e85021e2808c3e81030bac170827906ce55f202ac6ad06961ab40438055019e020406282b70d622a8c35680af14c603045128a430332467c3f187412b36461a060c43b0db22a0c0cc919f0fce1d9c54d85c914e902beae5838f018a0adc49c80550d622a8c06785d9015e10ec0608b8f0cce467c3f3876707dd03063588aa3019e176406282b7127202bc21d805501822b343ab87e70f0a10f41669261224613cc2848b07238a007c106812329e60eba060c0a706da3b7ca4e9104815f2fac5ce8a4b04c1015602a80c5056e033c057893901b60df402a80c5056e1ac455180cf015e24e4acf80c10d1210ec086857d003e10fc49e873f02461a7ca0994f309ce07e410783ae821b14246078381177d02be95280ae80ab033c28180cf178e015206dc28317d5033e3568071185a031415b86b11546033c0b9817b1a3617d406d40fd871e030411640db98ea1a1c5ef82f11a5633a421d85c10c9a0f1c1588d3301b619c413740db99d234342b8866b0899033e06786ad18ea01c4616808115520e3cacf8b2501820db415640cf8d622a8c3568c75087601c461680cf06fa567ca638b2506da029c11640cf8d5a31d40388c2d01022aa41c7959f298e2c941b6955681031ab404040c585fe001c356808125f22aa2040c511183d015619a8c16808326ec10089f2803f551c0058289000e0eac1d28003075a007c01f88a50d620a6c3328153052e055c8a387d90fae1d9c394850d138e28544d188e506120a548ab401f800e034c386400baa8e007c358800b00aa020402080c5257a033c2868438819f14345d191c9081103160408bdf29b22ee4045d1c90815010600f86b100160154040843f05fe0eac1d2849700060eb410481b3018a10dc44e850d0082245ca6c8897019e022c57080a711023bac0138eda81170b440458b00819f033c61640418082007a067ca1503662c9444b808b86da029c04540c58d620154040843f114a015c21c843b018a2ff41c09123220a1a7c1b694d115e903161ab8bf1014747245fb4081954624d4286818a80ab24e419a400b803e15f419a801f001601061d2959e8017007c005857d041202dc02a804101020bfc1d583a5092e000c1d681b3014e022c1b6812881173b7c74e8ed7004e3b3a02ac01f0afa21ea020cc3f0a023172005c01f0d620eac1038315001600fe26083690541007e1d58003040e007c01f94a7063a18b431c874b096900fe1d2801f03be0eac1d6803f0081010e086826c8083010400f845704360d8c00182070412028c359830706fd007e35983ab074a000c1d682070412010c18c831d0c5a18e425d829d003e022a021c3a5000607ec0208043018a115c09084b50aa20152062c17905fe0eac1d283ad09f203f40d04043874a000c0fd86b307560eb4103820926c219c48b08043018a036c23a91b1050a)) (q (ReplayFast.packedGroup 6 0x254080837a80330be4a398018816b0624032852713f9019603286af01fa134405a8276831350a445080d082df1abc00395450c5a0c74a14843f01a103f6007839107a20ca452040b5812e4174a08847f090607bc05a940b0372075401f818901f905960dc81d4816b50440f7915102ca4a24109825280d302d41138068825310ec21b812c8157160451840978756025c09481d50de20eb40b7932d09a222ac05e942b28960e2c1e580ab2742116c90a823514ca1e64451416987560c02094c097017a08240b7859702524cb426888ab28960eac003840702d200fc10483ad00ae288c04992710ced05a62ab831c825302f40038097075a0eac1c985eb265a22ac9288231058615d418c40378252033a00ec3a1209a0c5c0b4828f28524c84244801d006e458c300933700ad0a3e821904503363fec94e834f0159068e14181a2851716dcad2428186de0d52100c507018d05f631f8054818f031c2f6828b040205f453a8a59113e21349c58a7082fb080405180c7818e0fcc53940c7851e0a04534845714ea29cc1458201052628b4171929706ee1f5c52c87290ee6172c51d817d06720c2458d885b043e149c2928389133a07cc01c8095018e2284a2d88c885270a2c1a6858885030a2c1a6858914ea13141408a2d163628ea140c7c30d760a02147ca730d5e1bdc53c428b9492080451d828314f210cc1714283872217ac06c42818402499c537427982c2084a060c3b9285e030401e4253800e07560ea83408437086c79281d31e99086e0ed81d1204101be03783fc83e31ff480281d11e6907360e681f083ab086c0ea85091429086e0ea80ad0f9e0d5c43041d58d5e141c02641cfa412491c1ec40ad935e269c056833b13661abc19d89b30a2626b4572807580ea293a0e6c1cf05c614840e641cf83aa144c1c5821b039e034c1f485170399086e28d81cc83ab0d5c0ea420f83ae141c01d41eb8a0e075a0f1c17904fd075e4f58117841e07ac0eb820f0732045a0ebc20f181e078c1c78371177e086c99b8c8b1a02075c3ec87850d5e2a8c21b832319f1086e0f183e51a19083e546850f191507ae0f18d0d0522303c1b883e5177d075e0f1926719f10366357933724f6015406c820f0a0e080202ac0551545036606c8a89151601d453540d98986141c06c8a72815f02bc5514129814e04a2088c2f70221059e0b38bef0a1a2f8a0b3c167148e143c5f14167aa8e09a42838be2812f0b2404b40fd85160d8204bc09702ce003c35780fd13d1059ea54809704a60eb40b381eb2896015c53284e90c610016a14800481fb141c4e84097875a0e9426384d1090603f42698007012e1344129848309d2105ca1d81210b5623d204bc4d10906025c0ef80d6812f52a400181fb000e094c3f280970756086c1409361115608ca04bc007000607ec090819508964eac04b86f280a7075c02942398a1e1444200414d829a08e2136c4030a99099e1958be8840b1a341a282ce820b00940148104800b00141024227800a089a099c00502650546002815084cb0014a6b4261800a0d0a12cc0050791079e00281e68473001411c4257800a107a126c0050cc904ae002812a82a700140a94247800a0f8a122c0051b3503ce00280f2812300140484243800a1152120c0050d0905160028144845b00143884219800a563210ac00511cd08460028bc0841f0014547420d800a2ffa101c005191908060028a7683e3001450941e5800a2c8a0f1c0051a1507760028c1083ab00144d041cf800a27b20e6c00513a9070e00284f88377001460c41a7800a33c20d1c005155506860028a16833300145d8418f800a2f820c5c005154905ee0028d0682ef00146584175800a34e20abc005164d050e0028c98827b001427e412d800a30f2094c005173d048e0028b08822b001456f4109800a31fa005c4790376002a077c63d039e246a071cfe7220a07547a0404b81de01240d980e300964aac02e40ef81de071c0e98ffc81df416c0dd901681c702140d9930d000a470c0a982d7053103160d980c4809702140d9930d00924a8c0dc80e3239a53c4011805f027e478c03f80ef0095038e04281b3261a012495181b910920ebc92180230212031c1af80e301ca017c0bc827f009503ee00289de81533c3c05480fa821b28dc1ba8a2881fb46cc06b40db81ae0aaa067c0cf15a2143456440cf9592033c0d985071595033e564850f143501364da820113a1007600e85270099025e2f58096818b143c43240c189c608da05bcee50a4e3ad2057c0af148102d61fc9050815f29441688a8081471a444ef408b86ee0b8a02ac055155249d43378a8d0a0e29d202ac055054d02261d68280807303848d98038810f07641dd4081830a0b3a03cc1792a3d01c62df818e80df07340e88f1880af0014359403f89f6001602b8005000e00fa002c00500de1a8c038850d042901c6288800480df00142888055000a0cd402b803f000e0d342be86b108e201bc0388a2f147a29fc9ab95bb14420df4acf40718cb613149bc850d14dd01be002805500ae0d3419a803f000e15f4358847104ca13142888a3914be28ac504935706fa567c50f4057a54a015c2be80050a1a10e402a800500ae1ac4037807108e21434051407180aa0014358806f06ae14340388b95000a01541ab808a80e301542c3800480df) (ReplayFast.packedGroup 6 0x15460583d5261a04040ac40f981f22172048c091072203ea048c041016a1cdc04891f704d6026c04c818b0312054c07cd32901a1024602080b500be03e406f82450a1a024207cc7370116217460583a101be040402340ef83221cdc311862b09ca03ba07ac053038e076c78540b5816a0104045818301ea12bc0d1805f021a4c3407c41a380be02d40d181b8826b04d438e41a3808202d4257818301ea022a05ac1830082022c05a81d103b60e9480b40b58306010404581a302c202d20d1c18303463c8407080410415068e0c1805f0082022c0e983a503563cfc25794151561060e02f8091008205de287808a82c7143c048410d80be010404580f5150e12bc98681b881771414045405f8082022c05683cb05d6017c05d810d0c960dac28289f502c627e2086c24d0177043406f405f821a037c08683cb0082022c0bb851103da2854325868d015a0bac045805f134602ec227866106721cbc3e18977065e19e40aa823b0aba1064145945f035905de06f824c82c70e0c18f41318a22022a086c04101161444150806f986a0752020c10d000e0104037410d800e0a24056836b03aa551c126406f800e0754aa38007049a001c452850d134604340038289114a1434037838f075e2854056813128b6245c04982990882060c40a82be821b001c38640c7886210d4466923681470d5c08a408b8506028c10b808b148a068c10b8a371452451c3eb8729021a2a7c1ce8aa88117085c52280a3146e022c17481a30c96085c17192970fb21d9c0638a5705ae231c15194910b76044404f930d2566299c1be843b1a4a0ed2063c0fb02ed022e0518217043e28dc0d1864b018e46543eb8729042e29140518a3703462aa40458308818f068c2e58a668147085c14180a3254a295a051c2830146068c171821715520dc496687d90ece068c10b8a67018e172c4959157013e058a051c2830146068e0d182178a1a031a055c59d07f64ad202bc5ed00ad016e055805a84272a6402d4201879a016a0f9c21700b507be8d8805a83db0b7c02d41d9aae6016a0e7c5ed291906f6a36805a835b299402d4193892a016a0c5c25f00b50626938805a82fb1db402d417b920a016a0bbc6e900b505d6138805a82df54dc02d41658492016a0b1c47500b50556117805a82a3526402d414d8f4a016a0a5c57900b505062bb805a827717ec02d411f8bf2016a08dc5e500b5045e2f1805a8223174402d40df8d5e016a06cc5ed0af5015e8de805680a7076402940bf88ba0442057c1b3029500ce20b83bc802700cc009405b80b6015caa380ae80b7016c26e88f2815f016c26e819280b703640a680bf03aa02bc08f8aa30c7e46543e8913f0276016c33f847081b3037c05f80d881bf047c05f814d01be045c3ec8767028209a408d8c890726455c04f814585ae09f448082a28283015c0578aa30c7e045c3eb877302820ccc02d83c301be0a24aa2839105ae09f44809360822f0534057811f154618fc05f928d0d2a045c0b340df80ae02bc0a68aa30c7e02fc1c9933703aa051406f87d90fae1d9c3d0877304ce05440aa8c89238e2c120aac0af1546130c2838ca7039e327a0a8c05b05e202bc551863f017e09a461c8ae718d2050412783270a9105360d6813a823f04ec0d680af0b96053453087b10b762a8c08f8c71072653420a6c0af0b9602fc2858268827702fc67685071929046e55180bf00b630341ab8d08822f0dc40ea40bf986a015a02dc0bf1482551c02d8bdc81bf2b8c05740d984022a2a05fcbbd0a0e2eb2057c0af0316143c0bb40af815e551c0ba850d02ed02be0bb850702f5015605f905b03b63cb2026c04d2a8e015200ec31b0e5a149c00e861912d5015602681f7234e01540b288a70c5a037c0fa933704a60c741908163075221fc480865724c50156498804d8d5e012c06c91a7009a012c2d580af007a23ca026c04b0d46068c08b804d0666012c063933700aa1a8c0d185bf0fb21e145af87d70ee618fc0a08565151230142808a92822f1a8c02581a30b7e0ebc16680c705ca1eb435d804d82fa1a8c8cb81a28083045c073839905be0104026411781ce551c0ea40418a020102073c2df00ad02fe0e3957a80df007c0ea406ba2964a1c03781610f8a082c03580e1074a04f4a09821b05c60f3c063406f874a04f4037828323a207242828c3501ae142c4f2406f827a01bc05f918510d501be09e80d707560eb469d80570bda01bc073811a80df035c03782db02760f5c977835f074e053205fc1d503e6145205ac3a50355002e98680f503724a8c11480b5017e002c024811702aa054494e814c822f0124a7882d70299002e1d180b5017e05540b78117001505be0a9838d00d10556986891f04ad002e05a8229261a02fc951803f04ae247c2718237029a1aa411c800a822f05b401f40bf845202fc9148095020206341d7929922e102fe04a8101031a0d6492f40b584524c340de80bf012a0404004925f0319011e986891b00ae02d402384e7019102d6986891b012a015c16f80b5123e139c17c8068816b4c3402b80b50de226c403440b5812a542c165822f00d309042888150808f0b7c1d781ed261a248c0308095057a0e2415d812523ee0f3412f804702aa06fc006892080cb1abc0b7930d01fa01944fe80d1016a2bcc82f839109360ebc034811681fb))) (q (q (ReplayFast.packedGroup 6 0x12e005804d01f5012622d84650385011e0c78509042100d609e81210069006e12c801b0191011601681048063035c0e4402180820bfc04580fb03da07fc1d7800b016a1cdca8588d701e2040460592a3005e01ac2b680cb107e026c0188551040202a40db400d801a011c00f8096801b011c34687d3001a0014022813d0082024c041802103520b22022c0130372003602380a5027a139c272942908d211fc02482c9012603ec46887d30082004c0c0818503da22e43e981b3014a0e3c02d80450a52018402c81ed001a0974031804b115e45bc8204063a89a06fa022c8b90a52018c022405b823607b40a484d9242a05ec367859c808b10bc0f680cd008a016a031c2ff07ce018c1f881711f9e3dd4111905280b707b491b80608093011c09e847f09ca139c05280fb00910116294804501663f1c28680c680a312ac254803380660202024c7d30082061416a84cf099a0604217805103da010426683a105a60d1c02494c70ee9012626680410222016c23594370159011e09e80e708be022c34684830016011c1d583ad0142010400c83a50091011e052800b01ce120c273801308be022c346842f2652011c28880fb074201cc02a815504c9011e009868d011e011c02080bd011201a2073c08b014a1c62069c01300160c0400340c9802608b41bc836d0419020634684e50101023e04580130032023c04a83ec817f0e8400c40bd81f2022a05dc38900e502ce454821511da10cc44640ada3e209ea024c00b11ae026402440a581be10ec33d80df087610dc096878715d21f4489f91bd0ed6004c33f803b011502861d28073a37a039c952803d036601cc04a80f680e701cc01e81b3075e4914029409f80a6022a039d1c300de0a1c9d080728093022c047809500924a1c19b4073a50e46cc19b406fa54a001c00940498366004c02992a30165004e009806f0179004e02480731336004a039c5090025012602485030025012602480730716034c4cc92a5079602244fa896d228e0dd43eb8729073a27c2039c0130d460f12024c131002702fc06f86c1237202ec50a863f0d1a004c02080ad13460bc404f80a1052e113c140824f00e6022c0b9837d014a06a402440a18aba02fc0f692bb0ce24e4408b816f037a0bdc0a883dd277a05d204fca150026268c33089c7251a1f643b391f90b9602fc08c84bd00e60a5c50195cf043e053404f915713ad01ce00980ad0082268c1788a15138e4a343e885cb0c7e113c140808b02e6065c89e8a0b082213ac4eb4013942a271c94687d70ee6004c4d187eb254a0f2a009ca150192132404489770176271c94687d70e521f643b385cb08d218fc411867514064aec23989d70796091c8ab919d00e6088418780a107820bbc17680128193285405d89c7251a1f5c3b985cb0192268c58d83cb08e64aea064d4e9023102ee09e89d70176278c4e382f3078e280a05dc0c913ae117c3468a150c7e46144e385cb22ca10c43ec87d70ece1dcc20e83bf017603ac25e850f0116061c0da804105ea4e4450183d9141503ae4a0893f262102ee00f80ba819307544f782dd018b142c04540bf81f601be8de806e817b07340d040bb818a022a05ac35b000102be0579547017502be27f8202810b0424168819880ff46f4036807f192e551c0f5407faa8e13fc0eb406d8322002a025cfc920aa1284025404f82960504027406ba9ea07040e28e7680bb18b49b094f30641012e7b780af1f91012600f8048807b06cc005c00b007e012c01e806d2546022c139930d03e1012e02e804102f201ac01e804b021601fc036800b011600fc4a0865d01be0ecc09f404b80da002c045804b007e07c2025c03d009601fc02e806d00d64a8c005930d037218ac316804102f2075412a82bb007e250491380fb0315012e036804b011501fe02e804102f200f4035827e80bb46f402e406d807a01b41d282fa80db002c01e8161008203240bc813680d71a2c02ec00b019100f602e803d23860104005808b074a0eac1cb80e10452131c18e803f237d0176005808b007e11f201ec00b011601ac0e1847c801700f40b6800a807b0174278845f0e05002e02e803d00d6022c29884f108be002c0ea405d817e022c0b6806d03aa0174005853080bb01b40b6805d008101b60ad841902da01040368179017a02142d585b70d1a08642c59391047e03ec0f681ad04da12cc951807f04ea00a409c824b016a533205fc0bd0832056c3469287075a01ac8a5944702da010403680bf01d64e4403f802904960a2a05fc419288e4b6404583a5072d02f620c80f5017e022c16480bd01fd02fe0a98219099a461407a80050832056c346806d017e162c9c8802f02d2021404580490a6203ec15a81ad0456160207ac68d02da078c0204085a44e021203fd2a3028e04fc8f1821900fe03d40a9c16d008103d60bc936304c1021649f808b22b2021429880b5874205b4152804080a703d40298f13038a3f32044c303237a0e2c04480e7075e03ec08883108123040448d4051871e014203cc00f2a8e01e2026c393009901e600791bd012201e40204091811646f434580410322078c23e40718bae1594038405f807e1394346819c809301240fa808a8083017c1d2818300be02d4020808b23660244086c1a5073d024605a810700bf024402080b500be022c0b180558116) (ReplayFast.packedGroup 6 0x12240e540018012000400183d50012003c0f680df000a026400c836308ca16dc02083af0036053415c80c300424854169401b8006002400780df000a026400c85a5001e002402081ed261e53441d8401980060574017803f0121005e06f838f000900261d280030f2e010400781ed002e542c39b8019004605d4004808b020e00c40864017801e07b40018797002e006c0ec4017801e007c06f801704b209940958357004e0de42848ad6804f14240ee40178006003c0f080df003e1e5c08383ab002e2b1c0138ed71dbe3a741948046804f03cc01b80a703c9005e02083ab000607f40b987d10fb644fc37a81af0362044c18e82e7002e029c9348166802f07f40018173001e078406f801f00821f6c37a81af02260eac18c8107019e005c1318027106500c600780df0075009e00780df0756007c04b8003030a081c1048041006219dc01394a700ce013c3a49419262219cc019403180060784007811129a1009e17e800f0756000c0ef818103c207b40208677294e009c202813b07fe23d2013c003001e077c0f081ed042500660018041031a043c08083ab0031008600780df000a01bca05800f01be07b41e8806100420274007827713fa04941968251016e127409a828c8003000c1438001012a04040ca8285036a00bc024800f01be030c02082af057616dc2d283af29e60b4c24482c5132e1b24099402183ce0962008c003001e50a444a816b047a512c0d691ea800b001c002801107420082008c007000600140808c0b2546027a002c007000a004402080030e6e03bc1d0808e800b000c00381910116004439b8053261a0014273800f02aa015428882648023000c00391f7013244ec03e826b248a010400781890ced001e05d808a800b021c90b4003800a001c0078003022200d408d825b0311001634780410c66001c0028394800f001c2d9800504ae1a9a005c00f02220e3ca684007801e000c08880350062067c0058007000a009c01f815b0832062402280d3286e0e8400840318b56095c0134003800a00c4005803900060e941d581fb01a602e401f83de8073002c01c80318062002a01ac035000a003c00580df003e0eac06986f2806b002c00d8031800a02c40dc401b8b6a16dc0078154800b002c01883ab000a001c018801b074207d49d3826f007d001600380310626006c002800f0c4e04f40f68035074207d49d39391007a506c08f807b011a003c0b2403d801e06b412b4035800e00c455e800f01be0d1c0f6831700360c4c00282ff04ae4c7c9d980e9033600741d081f503ee039411283e7006a132401d80b70a4e035406e9036806b2c942868af4806300c4007801f01be1bcc01883a5003e003c00d80df000e07b40608035268a19ca01cc209000600e201dc2650a1a032201cc3a5112d00de0798037014e028c0ab4031801e07b4221401b804e006c1f58003074a035c0fd40278016035c03b401b80364a8c04580db074a00c200dc0d70036040c0fb401b803e035c9d3810303f5003e00783a50035003e07d800f00fe00e400d8027041d00e6007801b01f601fc01380c503ad009e8de80410cde117c1a893030976007c69d84cd01d9003e07d91bd008205e400d8039001e007c045914b055200f2007c01b00720eb41d580fb237a010417f86a3001e09e40258027098643bc7f49107219a0ca40a791730e6a1d341c34027803603ec01c83ab237a010413c804b01160eb417f80270086013421b803a809b057c882404384f210bc0e783ff081a0edc2c78043125e005a021c21100e22eea013c01b01f600e41d591bd008209e4025800f075a0bfc8d98043004e0edc28f4027893e441486580271fcd012e0d9914b007b073c01e91b3014a038a01cc04d01f646f402b803902ee141caa3824301f6551c99b801b04120eb428081a7012623aa01cc0fb237a012c106808508b2006c365803b0071015e02680fb237a0dc402b8b8d00b2002c99b9547149e04745f94059803603ec8d986ca80af015c07d404d81f646f4064804d00af4cdc02b404d81f646f400d805b019251bc083825900ba04540268437075a46f4031801f00b1018e8de808b2296073c031812f03ba19bc076919280c722047ef405d81f646f41b680c90a0e4aac091405b81f646f400d800b266e007c064805700b20db4283812280b3141c0ee405781f646f41b88074809b14040dd400981160284020809501c208a400495a30639012e05781428037015c02580fb0036010493a83910cde013404591bb00a5013693a866f0c5a0e441cd88ff274e0d2418e4043814a03ea00dc059009a03eca1b83d524ea0e44337866d001e010c01d805b00ba0194a30801a80bb03eca1b805924ea0e44337866d001e010c01d805b086e17ac020834707520b0c14282330c5a0104026832100ba007424480d90ca25184456812b0ad605fa02dc62d00820acc8b08321003a5184068850715ae0dc4091404381f6016402088d7181603f4021823306a5016602680fb286e0254345804100b201b4a8588d701fa0b5c2728205059602fc33693a9015501661c98144809b0164a1b804d00f203ea026c04d0096250407d8393255607e41d9943880b303ec03c91bd28c224f44a3812906e21daa026c04b0116013448d8101254603ec8de8c0b107d0136025930d011603ec8de826b107d)) (q (ReplayFast.packedGroup 3 0x3c001891b007e139c346818b0e7e00345614011801e07b40008041005a009401480110d9e07ba008c003243a1a3402082f50052009401680010012003c0f680df000a0ebc1a4930f024e1e7422c821d059e006427485a30b5605f4007845909d2000c98880110e1e153c00a81ac8033000402082f5001e07b400483af00061e7410e823b243a1a340ec80df0666139ca14818b003a034406786510256099433183572a1e293a000c2850006026400781ed0012037c0208005075e0d249878179003200ac1b194bd027a00040fc88ff0036007c23f819703e5007e001813d02f20144130401b800602642db85b510ae) (ReplayFast.packedGroup 2 0x1300020a4400340018012003c0018001298e037c00580048003003c0048017001e00240f6800301be00140008011001a040400a82d903d2064a00ac00f03da00241d7800300820004006885702020d24093801101be00140bc803f09ca122402f818504f607bc2a993a8801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28871 : (runProg 6 (evenMask 217) (s28871,get4 s28871 0) p28871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h87 h91 h94 h96 h102 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28871 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u78 78) u102 102),Z7301,(R u1 Z6 1)⟩,⟨(R u48 Z771 48),(R (R Z4892 u78 78) u114 114),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u68 Z1853 68),(R Z5541 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2902 128),(R Z6410 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z173 68),Z4309,(R Z7479 u46 46),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z5017,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2174,(R Z5716 u103 103),Z2174,Z2174⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6732,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4586,(R Z7728 u46 46),(R u65 Z418 65)⟩,⟨Z1299,Z5156,Z1299,Z1299⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z5808 u124 124),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3488,Z6886,Z3488,Z3488⟩⟩,⟨⟨Z638,(R Z4789 u78 78),Z638,Z638⟩,⟨Z1566,(R Z5409 u124 124),Z1566,Z1566⟩,⟨(R (R Z2716 u114 114) u124 124),Z6106,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3741,(R Z7085 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4046 u78 78),(R Z7366 u46 46),(R u65 Z27 65)⟩,⟨Z882,Z4911,Z882,Z882⟩,⟨(R Z1948 u46 46),(R Z5575 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),Z6502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z238,(R Z4366 u91 91),(R (R Z7527 u46 46) u94 94),Z238⟩,⟨Z1114,(R Z5048 u124 124),Z1114,Z1114⟩,⟨(R u47 Z2207 47),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R Z3209 u94 94),(R Z6760 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z476,(R Z4673 u114 114),Z7782,Z476⟩,⟨(R Z1339 u94 94),Z5189,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 Z2421 47),(R Z5855 u114 114),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3547,(R Z6922 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z658,(R (R Z4811 u78 78) u91 91),Z658,Z658⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5453 u91 91) u102 102),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u117 Z2739 117),Z6190,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,(R Z7128 u94 94),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u114 114),Z7423,Z88⟩,⟨Z941,(R Z4962 u91 91),Z941,Z941⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5663 u102 102),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2948 57),(R (R Z6556 u46 46) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z4490 u102 102) u114 114),(R Z7633 u94 94),(R u87 Z310 87)⟩,⟨(R u87 Z1176 87),Z5086,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2245,Z5757,Z2245,Z2245⟩,⟨Z3341,(R Z6796 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z541,Z4730,Z541,Z541⟩,⟨(R Z1415 u32 32),Z5338,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2585,Z5958,Z2585,Z2585⟩,⟨Z3591,(R Z6995 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4845 u78 78) u102 102),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1718,(R Z5479 u91 91),Z1718,Z1718⟩,⟨(R u53 Z2756 53),Z6260,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3858,Z7179,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4146 u103 103),(R Z7447 u94 94),(R u4 Z156 4)⟩,⟨(R u4 Z990 4),(R Z4998 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2123 121),(R (R Z5694 u102 102) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),Z6646,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4542 u103 103) u124 124),Z7673,(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),Z5114,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2320 u46 46),(R Z5780 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,(R Z6840 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z577 68),(R Z4752 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1497 u94 94),Z5381,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2668,Z6030,Z2668,Z2668⟩,⟨Z3651,(R Z7049 u46 46),Z3651,Z3651⟩⟩,⟨⟨Z734,(R (R Z4865 u78 78) u124 124),Z734,Z734⟩,⟨(R Z1814 u103 103),(R Z5508 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2820 53),Z6326,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3881,(R Z7238 u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4018 u78 78),(R Z7328 u46 46),(R u1 Z11 1)⟩,⟨(R u96 Z792 96),(R Z4896 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1860 68),Z5551,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2908,Z6426,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4322 u91 91) u102 102),Z7507,(R u1 Z180 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5024,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2180,(R Z5721 u103 103),Z2180,Z2180⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6737,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4603,(R (R Z7737 u46 46) u94 94),(R u65 Z427 65)⟩,⟨Z1310,Z5163,Z1310,Z1310⟩,⟨(R u48 (R u47 Z2407 47) 48),Z5813,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3495,Z6901,Z3495,Z3495⟩⟩,⟨⟨Z644,(R Z4795 u78 78),Z644,Z644⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5416 u124 124),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u53 Z2722 53),Z6122,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3760,(R Z7097 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4052,Z7381,(R u65 Z31 65)⟩,⟨Z890,Z4920,Z890,Z890⟩,⟨Z1984,Z5583,Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R Z6518 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z249,(R Z4379 u103 103),(R Z7553 u46 46),Z249⟩,⟨(R Z1126 u94 94),(R Z5055 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,(R (R Z5744 u103 103) u124 124),Z2224,Z2224⟩,⟨(R u128 Z3244 128),Z6773,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4690 u114 114),Z7789,(R Z491 u78 78)⟩,⟨Z1347,(R Z5313 u91 91),Z1347,Z1347⟩,⟨(R u48 (R u47 Z2463 47) 48),(R (R Z5860 u114 114) u124 124),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3566,Z6934,Z3566,Z3566⟩⟩,⟨⟨Z666,(R Z4817 u78 78),Z666,Z666⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5458 u91 91) u103 103) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2743 117),Z6210,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3823,(R (R Z7133 u46 46) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4110 u124 124),Z7428,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z956 87),(R Z4968 u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5669 u102 102) u124 124),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2952 57),Z6580,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,(R Z4506 u102 102),(R Z7644 u94 94),Z334⟩,⟨(R u87 Z1180 87),(R (R Z5091 u91 91) u103 103),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u48 Z2261 48),(R Z5762 u114 114),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3355,(R Z6802 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z4736 u78 78) u91 91),Z546,Z546⟩,⟨(R u96 Z1432 96),(R Z5362 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2639,Z5974,Z2639,Z2639⟩,⟨Z3602,Z7003,Z3602,Z3602⟩⟩,⟨⟨Z716,(R (R Z4850 u78 78) u103 103),Z716,Z716⟩,⟨Z1734,(R Z5486 u91 91),Z1734,Z1734⟩,⟨(R u53 Z2760 53),(R Z6278 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3862,Z7191,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4178 u124 124),Z7453,(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R Z5002 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2136,(R Z5698 u102 102),Z2136,Z2136⟩,⟨(R u57 Z3013 57),(R Z6660 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4548 u103 103),(R Z7688 u94 94),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5135 u102 102) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u111 111),(R Z5787 u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3424,(R Z6846 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4757 u78 78) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1506,(R Z5387 u124 124),Z1506,Z1506⟩,⟨Z2674,Z6046,Z2674,Z2674⟩,⟨Z3677,(R Z7064 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z742,(R Z4872 u78 78),Z742,Z742⟩,⟨(R u4 Z1822 4),(R Z5528 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6342,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,⟨Z3885,(R Z7252 u94 94),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4027 u78 78) u114 114),(R Z7343 u94 94),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4900 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u57 Z2921 57),Z6462,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4330 u91 91),Z7514,(R u65 Z207 65)⟩,⟨Z1082,Z5028,Z1082,Z1082⟩,⟨Z2186,(R (R Z5726 u103 103) u114 114),Z2186,Z2186⟩,⟨Z3158,Z6742,Z3158,Z3158⟩⟩,⟨⟨Z436,(R Z4612 u124 124),(R Z7748 u94 94),Z436⟩,⟨Z1316,(R Z5179 u114 114),Z1316,Z1316⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z5823 u114 114),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3503,(R Z6907 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4799 u78 78) u91 91),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5429 u91 91),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u53 Z2728 53),Z6142,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,(R Z7114 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4074 u102 102),(R Z7388 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,Z4948,Z911,Z911⟩,⟨(R u48 Z2032 48),(R (R Z5653 u102 102) u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2940 121),(R Z6538 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4406,(R Z7578 u94 94),(R Z275 u78 78)⟩,⟨(R u87 Z1160 87),(R Z5076 u102 102),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2236 u111 111),(R Z5748 u103 103),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6781,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z514,Z4701,Z514,Z514⟩,⟨Z1367,(R Z5323 u91 91),Z1367,Z1367⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5865,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩,⟨⟨(R Z676 u46 46),(R Z4824 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1659,(R (R Z5462 u91 91) u103 103),Z1659,Z1659⟩,⟨(R u117 Z2748 117),Z6226,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3829,Z7143,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4118,(R Z7434 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4975,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2093 57),(R Z5675 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),Z6606,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4518 u103 103),(R Z7650 u94 94),(R u4 Z341 4)⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5101 u91 91),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z5766,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3375,Z6823,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z555 4),(R Z4742 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R Z5368 u103 103),Z1469,Z1469⟩,⟨Z2649,(R Z5990 u94 94),Z2649,Z2649⟩,⟨Z3613,(R Z7018 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4855 u78 78) u103 103),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R (R Z5496 u91 91) u114 114) u124 124),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u117 Z2783 117),Z6298,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3873,Z7196,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4266 u102 102),(R Z7457 u46 46),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z5007 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2157 u46 46),(R Z5704 u102 102),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),Z6682,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z384,Z4554,(R (R Z7693 u46 46) u94 94),Z384⟩,⟨(R u57 Z1248 57),(R (R Z5142 u103 103) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u111 111),Z5794,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3430,Z6854,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z592 68),(R Z4764 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,Z5392,Z1510,Z1510⟩,⟨Z2681,(R Z6062 u94 94),Z2681,Z2681⟩,⟨Z3708,(R Z7072 u94 94),Z3708,Z3708⟩⟩,⟨⟨Z752,(R (R Z4877 u78 78) u114 114),Z752,Z752⟩,⟨(R u4 Z1831 4),(R Z5532 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2880 u64 64),Z6366,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R Z3978 u78 78),(R Z7261 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4038 u78 78) u124 124),(R Z7356 u94 94),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4905,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),Z5564,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2928 57),(R Z6478 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4356 u91 91),(R Z7522 u94 94),(R u65 Z218 65)⟩,⟨Z1093,(R Z5042 u114 114),Z1093,Z1093⟩,⟨Z2191,(R Z5730 u103 103),Z2191,Z2191⟩,⟨(R (R Z3182 u46 46) u64 64),Z6748,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z461,Z4620,(R (R Z7759 u46 46) u94 94),Z461⟩,⟨(R Z1335 u94 94),Z5183,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u47 Z2416 47),(R Z5835 u124 124),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3531,(R Z6913 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R Z4805 u78 78) u91 91),Z653,Z653⟩,⟨Z1595,(R (R Z5445 u91 91) u102 102),Z1595,Z1595⟩,⟨(R u53 Z2735 53),Z6162,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,Z7122,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4088,Z7405,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u114 114),(R (R Z4954 u91 91) u102 102),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u48 Z2039 48),(R (R Z5659 u102 102) u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2944 121),(R Z6549 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,Z4418,(R Z7591 u94 94),Z281⟩,⟨(R u87 Z1167 87),Z5080,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2240 u111 111),(R Z5752 u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3323,Z6787,Z3323,Z3323⟩⟩,⟨⟨Z523,Z4720,Z523,Z523⟩,⟨Z1398,Z5331,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3583,Z6976,Z3583,Z3583⟩⟩,⟨⟨Z708,(R (R Z4840 u78 78) u102 102),Z708,Z708⟩,⟨(R u65 Z1692 65),(R Z5472 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2752 117),Z6242,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3837,(R Z7168 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4130 u91 91),Z7442,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R (R Z4991 u102 102) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2115 121),(R Z5679 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2999,Z6622,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4533 u103 103),Z7661,(R u4 Z351 4)⟩,⟨(R u87 Z1212 87),Z5107,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5776 u114 114) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3385,Z6830,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z563 4),(R Z4747 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1485,(R Z5372 u103 103),Z1485,Z1485⟩,⟨Z2662,Z6006,Z2662,Z2662⟩,⟨Z3641,Z7042,Z3641,Z3641⟩⟩,⟨⟨(R u47 Z724 47),(R Z4859 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1789,(R Z5502 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2808 53),Z6314,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3877,(R Z7217 u94 94),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4290 u114 114),Z7468,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z5011 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2163,(R Z5708 u103 103),Z2163,Z2163⟩,⟨(R Z3074 u64 64),Z6716,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4576,(R Z7708 u46 46),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z5147 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2397 u78 78) u112 112),(R (R Z5804 u114 114) u124 124),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3469,(R Z6870 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z605,(R (R Z4784 u78 78) u91 91),Z605,Z605⟩,⟨Z1520,(R Z5404 u114 114),Z1520,Z1520⟩,⟨Z2699,Z6082,Z2699,Z2699⟩,⟨Z3733,Z7077,Z3733,Z3733⟩⟩,⟨⟨(R Z756 u111 111),(R Z4882 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1837 4),(R Z5537 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2890 128),(R Z6386 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨(R Z3988 u78 78),Z7281,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4006 u78 78) u103 103),Z7302,(R u1 Z8 1)⟩,⟨(R u48 Z773 48),(R (R Z4893 u78 78) u114 114),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u68 Z1854 68),Z5543,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 Z2903 128),Z6418,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z174 68),Z4310,(R Z7484 u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z5018 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2175,(R Z5717 u103 103),Z2175,Z2175⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6733,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4588,(R Z7733 u94 94),(R u65 Z421 65)⟩,⟨Z1300,Z5157,Z1300,Z1300⟩,⟨(R u48 (R u47 Z2404 47) 48),Z5809,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3489,(R Z6891 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z639,(R Z4790 u78 78),Z639,Z639⟩,⟨Z1569,Z5411,Z1569,Z1569⟩,⟨(R Z2717 u124 124),Z6110,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3753,Z7086,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4047 u78 78),Z7368,(R u65 Z28 65)⟩,⟨Z885,(R Z4915 u114 114),Z885,Z885⟩,⟨(R Z1949 u46 46),(R Z5576 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),Z6509,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z243,(R Z4367 u91 91),(R Z7529 u94 94),Z243⟩,⟨(R Z1123 u94 94),(R Z5051 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2217,(R (R Z5741 u103 103) u114 114),Z2217,Z2217⟩,⟨Z3211,Z6764,Z3211,Z3211⟩⟩,⟨⟨Z482,(R Z4674 u114 114),(R Z7783 u46 46),Z482⟩,⟨(R Z1340 u94 94),(R Z5190 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 Z2427 47),(R Z5856 u114 114),(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3548,Z6923,Z3548,Z3548⟩⟩,⟨⟨Z660,(R (R Z4812 u78 78) u91 91),Z660,Z660⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5454 u91 91) u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u117 Z2740 117),(R Z6194 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3801,(R Z7129 u94 94),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4104,(R Z7424 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u23 23),(R (R Z4963 u91 91) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5666 u102 102) u114 114),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2949 57),(R Z6562 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u87 Z315 87),(R Z4498 u102 102),Z7637,(R u87 Z315 87)⟩,⟨(R u87 Z1177 87),Z5087,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u48 Z2248 48),(R Z5758 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3351,Z6798,Z3351,Z3351⟩⟩,⟨⟨(R Z543 u91 91),Z4732,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1419 u32 32),Z5339,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2623,Z5962,Z2623,Z2623⟩,⟨Z3593,(R Z6996 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z713,(R (R (R Z4846 u78 78) u102 102) u124 124),Z713,Z713⟩,⟨Z1723,(R Z5480 u91 91),Z1723,Z1723⟩,⟨(R u53 Z2757 53),Z6262,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3859,Z7182,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4150,(R Z7448 u94 94),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R (R Z4999 u102 102) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2125 121),(R (R (R Z5695 u102 102) u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z6653,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4544 u103 103) u124 124),(R Z7674 u46 46),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z5127 u102 102) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2326,Z5782,Z2326,Z2326⟩,⟨Z3417,(R Z6842 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4753 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1498 u94 94),Z5382,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2669,Z6034,Z2669,Z2669⟩,⟨Z3672,Z7053,Z3672,Z3672⟩⟩,⟨⟨Z736,(R Z4867 u78 78),Z736,Z736⟩,⟨Z1815,(R (R Z5521 u102 102) u103 103),Z1815,Z1815⟩,⟨(R u117 Z2833 117),Z6330,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3882,Z7242,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4020 u78 78),(R Z7333 u94 94),(R u1 Z12 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4897 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1862 68),Z5554,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2916 57),(R Z6434 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4326 u91 91) u103 103),(R Z7508 u46 46),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z5025,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2183,(R (R Z5722 u103 103) u124 124),Z2183,Z2183⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6738 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4604,(R Z7739 u94 94),(R u65 Z428 65)⟩,⟨Z1311,Z5164,Z1311,Z1311⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z5814 u124 124),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3498,Z6902,Z3498,Z3498⟩⟩,⟨⟨Z645,(R (R Z4796 u78 78) u124 124),Z645,Z645⟩,⟨(R u96 Z1582 96),Z5417,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u53 Z2724 53),Z6126,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3761,Z7107,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,Z7383,(R u65 Z32 65)⟩,⟨Z892,(R Z4940 u102 102),Z892,Z892⟩,⟨(R u47 Z1986 47),(R Z5584 u124 124),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2937 121),(R Z6520 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z250,(R Z4380 u103 103),(R Z7562 u46 46),Z250⟩,⟨(R Z1127 u94 94),Z5056,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2225,(R Z5745 u103 103),Z2225,Z2225⟩,⟨(R Z3263 u111 111),Z6774,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4691 u114 114),(R Z7819 u46 46),(R Z492 u78 78)⟩,⟨Z1349,(R (R Z5316 u91 91) u103 103),Z1349,Z1349⟩,⟨(R u48 Z2472 48),(R (R Z5861 u114 114) u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3568,Z6935,Z3568,Z3568⟩⟩,⟨⟨Z669,(R Z4818 u78 78),Z669,Z669⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5459 u91 91) u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2744 117),Z6214,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3826,(R Z7135 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4112 u124 124),Z7429,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),Z4969,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2083,(R Z5670 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6588 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4510 u102 102),(R Z7646 u94 94),(R u4 Z335 4)⟩,⟨(R u87 Z1181 87),(R Z5093 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2266,Z5763,Z2266,Z2266⟩,⟨Z3357,(R Z6808 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z548 4),(R Z4737 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5364 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2645,Z5978,Z2645,Z2645⟩,⟨Z3603,Z7004,Z3603,Z3603⟩⟩,⟨⟨Z717,(R (R Z4851 u78 78) u103 103),Z717,Z717⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5487 u91 91),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2761 53),(R Z6280 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3863,(R Z7192 u94 94),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4182,Z7454,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R Z5003 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2138,(R (R Z5699 u102 102) u124 124),Z2138,Z2138⟩,⟨(R u57 Z3015 57),Z6666,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4550 u103 103),(R Z7689 u94 94),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5136 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u111 111),Z5788,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3425,Z6850,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z587 68),(R Z4759 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,Z5388,Z1507,Z1507⟩,⟨Z2677,Z6050,Z2677,Z2677⟩,⟨Z3679,Z7068,Z3679,Z3679⟩⟩,⟨⟨Z743,(R (R Z4873 u78 78) u124 124),Z743,Z743⟩,⟨(R u4 Z1825 4),(R (R Z5529 u102 102) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6354,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,⟨Z3886,(R (R Z7253 u46 46) u94 94),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4032 u78 78),Z7344,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z4901 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),Z5558,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2922 57),Z6466,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4346 u91 91) u114 114),Z7516,(R u65 Z208 65)⟩,⟨Z1087,Z5031,Z1087,Z1087⟩,⟨Z2187,(R Z5727 u103 103),Z2187,Z2187⟩,⟨(R (R Z3179 u46 46) u64 64),Z6743,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z440,Z4614,(R Z7754 u94 94),Z440⟩,⟨Z1317,(R (R Z5180 u114 114) u124 124),Z1317,Z1317⟩,⟨(R u47 Z2412 47),(R (R Z5825 u114 114) u124 124),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3505,Z6908,Z3505,Z3505⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4801 u78 78) u91 91) u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1589 96),(R Z5430 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u53 Z2729 53),Z6146,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R Z7118 u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4078 u103 103),Z7399,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z913 u114 114),(R Z4949 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2033,(R (R Z5654 u102 102) u103 103),Z2033,Z2033⟩,⟨(R u121 Z2941 121),(R Z6542 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4410 u124 124),Z7582,(R (R Z276 u78 78) u102 102)⟩,⟨(R u87 Z1161 87),(R Z5077 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2237 u111 111),(R Z5749 u103 103),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z6782,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z515,Z4705,Z515,Z515⟩,⟨Z1394,(R (R Z5324 u91 91) u124 124),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5867 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3578,Z6941,Z3578,Z3578⟩⟩,⟨⟨Z705,(R Z4825 u78 78),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5463 u91 91) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2749 117),Z6234,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3830,Z7146,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4120,Z7436,(R u4 Z143 4)⟩,⟨(R u4 Z978 4),(R Z4976 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2095 57),(R Z5676 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2978 121),Z6610,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4520 u103 103),Z7654,(R u4 Z345 4)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5103 u102 102),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z2290 u112 112),Z5767,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3376,Z6824,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z557 4),(R Z4743 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R Z5369 u103 103),Z1470,Z1470⟩,⟨Z2659,Z5994,Z2659,Z2659⟩,⟨Z3620,(R Z7023 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1765,(R (R Z5497 u91 91) u114 114),Z1765,Z1765⟩,⟨(R u117 Z2788 117),Z6302,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3874,Z7197,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4270 u103 103),Z7459,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z5008 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2158 u46 46),(R (R Z5705 u102 102) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6694 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z387,(R Z4566 u114 114),(R Z7695 u94 94),Z387⟩,⟨(R u121 Z1268 121),(R Z5144 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2380,Z5795,Z2380,Z2380⟩,⟨Z3452,(R Z6859 u46 46),Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z4765 u78 78) u124 124),Z599,Z599⟩,⟨Z1517,(R Z5394 u124 124),Z1517,Z1517⟩,⟨Z2683,Z6070,Z2683,Z2683⟩,⟨Z3710,Z7073,Z3710,Z3710⟩⟩,⟨⟨(R Z753 u111 111),(R Z4879 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1833 4),(R Z5533 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2881 u64 64),Z6370,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨(R Z3980 u78 78),Z7263,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4040 u78 78) u124 124),(R Z7357 u94 94),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4906 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z5565,Z1937,Z1937⟩,⟨(R u57 Z2929 57),(R Z6480 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4358 u91 91) u124 124),(R Z7523 u94 94),(R u65 Z219 65)⟩,⟨Z1098,(R (R Z5044 u114 114) u124 124),Z1098,Z1098⟩,⟨(R u47 Z2194 47),(R Z5731 u103 103),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3183 u46 46),Z6749,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z462,(R Z4626 u114 114),(R (R Z7764 u46 46) u94 94),Z462⟩,⟨(R Z1336 u94 94),(R Z5184 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 Z2418 47),(R Z5836 u124 124),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3533,Z6915,Z3533,Z3533⟩⟩,⟨⟨Z654,(R (R (R Z4807 u78 78) u91 91) u114 114),Z654,Z654⟩,⟨(R u87 Z1599 87),(R (R Z5450 u91 91) u102 102),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u53 Z2736 53),Z6170,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3783,Z7123,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4090,Z7412,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z4955 u91 91) u103 103),Z917,Z917⟩,⟨(R u48 Z2044 48),(R (R (R Z5660 u102 102) u103 103) u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2945 121),(R Z6550 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z302 u23 23),(R Z4474 u102 102),(R Z7592 u94 94),(R Z302 u23 23)⟩,⟨(R u87 Z1169 87),Z5083,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2241 u111 111),Z5753,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3331,Z6788,Z3331,Z3331⟩⟩,⟨⟨Z526,(R Z4722 u124 124),Z526,Z526⟩,⟨Z1403,Z5332,Z1403,Z1403⟩,⟨Z2576,(R Z5872 u124 124),Z2576,Z2576⟩,⟨Z3585,(R Z6982 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4841 u78 78) u102 102),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u65 Z1700 65),(R Z5476 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2753,Z6246,Z2753,Z2753⟩,⟨Z3840,Z7173,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4134,(R Z7444 u94 94),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z4992 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2117 121),(R Z5683 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3000 57),Z6630,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4536 u103 103),(R Z7663 u46 46),(R u4 Z352 4)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5111,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5777 u114 114),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3386,Z6833,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4748 u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1487,Z5373,Z1487,Z1487⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3642,(R Z7043 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u47 Z725 47),(R Z4860 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1799,(R (R Z5503 u91 91) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2809 53),Z6316,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3878,Z7221,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4298,Z7474,(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),Z5012,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2164,(R Z5709 u103 103),Z2164,Z2164⟩,⟨(R Z3075 u64 64),Z6719,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4578 u124 124),(R Z7719 u46 46),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5149,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),(R Z5805 u114 114),(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3470,Z6872,Z3470,Z3470⟩⟩,⟨⟨Z609,(R Z4785 u78 78),Z609,Z609⟩,⟨(R Z1526 u32 32),(R (R Z5405 u114 114) u124 124),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6086 u46 46),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3735,(R Z7078 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4889 u78 78) u114 114),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1838 4),(R Z5538 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u128 Z2893 128),Z6394,(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7295,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4008 u78 78) u103 103),(R Z7303 u46 46),(R u1 Z9 1)⟩,⟨(R Z779 u32 32),(R Z4894 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1857 68),(R Z5545 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2904,Z6422,Z2904,Z2904⟩⟩,⟨⟨Z175,Z4311,Z7501,Z175⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5020,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2177,(R (R Z5719 u103 103) u114 114),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6734,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4590,(R Z7735 u94 94),(R u65 Z422 65)⟩,⟨Z1302,Z5161,Z1302,Z1302⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z5811 u124 124),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨Z640,(R (R Z4793 u78 78) u114 114),Z640,Z640⟩,⟨Z1572,(R Z5412 u124 124),Z1572,Z1572⟩,⟨(R (R Z2718 u114 114) u124 124),Z6114,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3756,Z7089,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u78 78),(R Z7373 u46 46),(R u65 Z29 65)⟩,⟨Z887,(R Z4918 u124 124),Z887,Z887⟩,⟨(R Z1950 u46 46),Z5580,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2934 121),Z6510,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z244,(R Z4374 u102 102),Z7533,Z244⟩,⟨(R Z1124 u94 94),Z5052,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2219,(R (R Z5742 u103 103) u114 114),Z2219,Z2219⟩,⟨(R Z3233 u64 64),Z6767,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4676 u114 114),Z7785,(R Z487 u78 78)⟩,⟨Z1343,(R Z5191 u124 124),Z1343,Z1343⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z5858 u114 114),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3550,(R Z6928 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z663,(R (R Z4814 u78 78) u102 102),Z663,Z663⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5455 u91 91) u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u117 Z2741 117),Z6202,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3806,(R Z7131 u94 94),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4106,Z7425,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z944 87),(R Z4965 u91 91),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5667 u102 102),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2950 57),Z6570,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u87 Z321 87),(R (R Z4502 u102 102) u124 124),Z7641,(R u87 Z321 87)⟩,⟨(R u87 Z1178 87),(R Z5088 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u48 Z2254 48),Z5759,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩,⟨⟨(R Z544 u91 91),(R Z4733 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1420 u32 32),(R (R Z5352 u102 102) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2634,Z5966,Z2634,Z2634⟩,⟨Z3594,(R (R Z6997 u46 46) u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4847 u78 78) u102 102),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1726,(R Z5484 u91 91),Z1726,Z1726⟩,⟨(R u53 Z2758 53),Z6270,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3860,(R Z7184 u46 46),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4166 u114 114),(R (R Z7449 u46 46) u94 94),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z5000 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2126 121),(R (R Z5696 u102 102) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z6654,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4546 u103 103),Z7676,(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),(R Z5128 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2328,(R Z5783 u124 124),Z2328,Z2328⟩,⟨Z3418,(R Z6843 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z581 68),(R Z4754 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,Z5385,Z1499,Z1499⟩,⟨Z2671,Z6038,Z2671,Z2671⟩,⟨Z3674,(R Z7058 u94 94),Z3674,Z3674⟩⟩,⟨⟨Z737,(R Z4868 u78 78),Z737,Z737⟩,⟨(R Z1816 u103 103),(R Z5522 u102 102),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6334 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,⟨Z3883,(R Z7248 u94 94),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4025 u78 78) u114 114),Z7337,(R u1 Z13 1)⟩,⟨Z811,(R (R Z4898 u78 78) u124 124),Z811,Z811⟩,⟨(R u68 Z1863 68),Z5555,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2917 57),Z6442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4327 u91 91) u103 103),Z7510,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z5026 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2184,(R Z5723 u103 103),Z2184,Z2184⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6739,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4608,(R Z7742 u94 94),(R u65 Z430 65)⟩,⟨Z1313,Z5171,Z1313,Z1313⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z5815 u124 124),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨(R Z646 u78 78),(R Z4797 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1583 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2725 53),(R Z6130 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3762,(R Z7108 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4064 u91 91),(R Z7384 u46 46),(R u65 Z33 65)⟩,⟨Z895,(R Z4941 u103 103),Z895,Z895⟩,⟨(R u47 Z1995 47),(R Z5585 u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z254,Z4382,Z7567,Z254⟩,⟨(R Z1128 u94 94),(R Z5073 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2230,(R Z5746 u103 103),Z2230,Z2230⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6775 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z493,(R Z4692 u114 114),(R Z7833 u46 46),Z493⟩,⟨Z1358,(R Z5318 u91 91),Z1358,Z1358⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5862 u114 114),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3570,(R Z6936 u94 94),Z3570,Z3570⟩⟩,⟨⟨(R Z674 u46 46),(R Z4822 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5460 u91 91) u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2745 117),(R Z6218 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3827,Z7139,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4114,(R Z7430 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z4973 u114 114),Z970,Z970⟩,⟨(R u57 Z2086 57),(R Z5671 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z6594,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4511 u102 102),(R Z7647 u94 94),(R u4 Z339 4)⟩,⟨Z1182,(R (R Z5099 u91 91) u124 124),Z1182,Z1182⟩,⟨Z2270,Z5764,Z2270,Z2270⟩,⟨Z3359,Z6812,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4739 u78 78) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5365 u103 103),Z1447,Z1447⟩,⟨Z2647,Z5982,Z2647,Z2647⟩,⟨Z3606,(R Z7005 u46 46),Z3606,Z3606⟩⟩,⟨⟨(R u47 Z718 47),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z1762 u114 114),(R (R Z5494 u91 91) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3866,Z7193,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4186,Z7455,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z5004 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2140,(R Z5701 u102 102),Z2140,Z2140⟩,⟨(R u121 Z3036 121),(R Z6673 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4551 u103 103),(R Z7691 u94 94),(R u68 Z378 68)⟩,⟨(R u57 Z1244 57),(R Z5137 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2345 u111 111),Z5792,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3427,Z6851,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z589 68),(R Z4760 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,Z5389,Z1508,Z1508⟩,⟨Z2679,Z6054,Z2679,Z2679⟩,⟨Z3697,Z7070,Z3697,Z3697⟩⟩,⟨⟨Z745,(R Z4874 u78 78),Z745,Z745⟩,⟨(R u4 Z1827 4),(R Z5530 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2859,Z6358,Z2859,Z2859⟩,⟨(R Z3974 u78 78),(R Z7255 u94 94),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u78 78),(R Z7349 u46 46),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4902 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),Z5562,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2926 57),Z6470,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4350 u91 91),Z7517,(R u65 Z212 65)⟩,⟨Z1088,Z5032,Z1088,Z1088⟩,⟨Z2188,(R Z5728 u103 103),Z2188,Z2188⟩,⟨(R Z3180 u64 64),(R Z6744 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z452,Z4616,(R (R Z7755 u46 46) u94 94),Z452⟩,⟨Z1322,(R Z5181 u114 114),Z1322,Z1322⟩,⟨(R u47 Z2414 47),(R Z5827 u114 114),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3528,Z6911,Z3528,Z3528⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u87 Z1593 87),(R (R (R Z5443 u91 91) u102 102) u103 103),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u53 Z2731 53),(R Z6154 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,Z7119,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4080 u103 103),Z7400,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z914 u114 114),Z4950,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u48 Z2035 48),(R (R (R Z5657 u102 102) u103 103) u114 114),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2942 121),(R Z6546 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4414,Z7586,(R (R Z279 u78 78) u102 102)⟩,⟨(R u87 Z1163 87),Z5078,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2238 u111 111),(R (R Z5750 u103 103) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3319,(R Z6783 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z517,Z4714,Z517,Z517⟩,⟨Z1396,(R Z5326 u91 91),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5868,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,(R Z6942 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z706,(R (R (R Z4838 u78 78) u102 102) u103 103),Z706,Z706⟩,⟨(R u1 Z1668 1),(R Z5465 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2750 117),Z6236,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3833,(R Z7159 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4126,Z7437,(R u4 Z144 4)⟩,⟨(R u4 Z980 4),Z4977,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2105,(R (R Z5677 u102 102) u124 124),Z2105,Z2105⟩,⟨(R u121 Z2979 121),(R Z6614 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4522 u103 103),Z7655,(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R Z5104 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5774 u114 114),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3378,(R Z6825 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4745 u78 78) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,(R (R Z5370 u103 103) u124 124),Z1472,Z1472⟩,⟨Z2660,Z5998,Z2660,Z2660⟩,⟨Z3632,Z7025,Z3632,Z3632⟩⟩,⟨⟨Z722,(R (R Z4857 u78 78) u103 103),Z722,Z722⟩,⟨Z1782,(R (R Z5498 u91 91) u114 114),Z1782,Z1782⟩,⟨Z2806,Z6306,Z2806,Z2806⟩,⟨Z3875,(R Z7198 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4272 u103 103),Z7462,(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z5009 u103 103) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2159 u46 46),(R (R Z5706 u102 102) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3072,Z6713,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z389 1),Z4570,Z7699,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5145 u103 103) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5802 u114 114),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3456,Z6861,Z3456,Z3456⟩⟩,⟨⟨Z602,(R Z4766 u78 78),Z602,Z602⟩,⟨Z1518,Z5396,Z1518,Z1518⟩,⟨Z2684,Z6074,Z2684,Z2684⟩,⟨Z3713,Z7074,Z3713,Z3713⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4880 u78 78) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1834 4),(R Z5534 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2883 u64 64),Z6378,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨(R Z3986 u78 78),Z7272,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u78 78),(R (R Z7358 u46 46) u94 94),(R u65 Z25 65)⟩,⟨Z859,Z4907,Z859,Z859⟩,⟨(R Z1945 u46 46),(R Z5573 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2930 121),Z6486,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,(R Z4362 u91 91),(R Z7525 u94 94),Z225⟩,⟨Z1100,(R Z5045 u114 114),Z1100,Z1100⟩,⟨(R u47 Z2196 47),(R (R Z5738 u103 103) u114 114),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u128 Z3196 128),(R Z6754 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z464,Z4634,Z7770,Z464⟩,⟨(R Z1337 u94 94),Z5186,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u47 Z2419 47),Z5837,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3545,Z6917,Z3545,Z3545⟩⟩,⟨⟨Z655,(R (R Z4809 u78 78) u91 91),Z655,Z655⟩,⟨(R u96 Z1637 96),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2737 117),Z6174,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3784,(R Z7124 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4092,(R Z7413 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u23 23),(R Z4956 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u48 Z2047 48),(R (R Z5661 u102 102) u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R (R Z6553 u46 46) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z303,(R Z4482 u102 102),Z7599,Z303⟩,⟨(R u87 Z1172 87),Z5084,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2242,(R Z5755 u114 114),Z2242,Z2242⟩,⟨Z3333,(R Z6789 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z532,(R Z4724 u124 124),Z532,Z532⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨Z2581,Z5923,Z2581,Z2581⟩,⟨Z3586,Z6986,Z3586,Z3586⟩⟩,⟨⟨Z710,(R (R (R Z4843 u78 78) u102 102) u114 114),Z710,Z710⟩,⟨Z1706,(R Z5477 u91 91),Z1706,Z1706⟩,⟨(R u53 Z2754 53),Z6250,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3841,Z7176,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4142 u102 102),(R Z7445 u94 94),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z4993 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2119 121),(R Z5686 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3001 57),Z6634,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4538 u103 103),Z7665,(R u4 Z353 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5112 u124 124),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2295,(R Z5778 u114 114),Z2295,Z2295⟩,⟨Z3412,(R Z6835 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z566 4),(R Z4749 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1495 u94 94),Z5374,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2666,(R Z6014 u46 46),Z2666,Z2666⟩,⟨Z3647,Z7047,Z3647,Z3647⟩⟩,⟨⟨Z732,(R (R Z4862 u78 78) u114 114),Z732,Z732⟩,⟨Z1805,(R Z5505 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2817 53),Z6318,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3879,(R Z7228 u94 94),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4302 u124 124),(R Z7475 u46 46),(R u68 Z171 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5013,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2166,(R Z5713 u103 103),Z2166,Z2166⟩,⟨Z3076,Z6725,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z398 1),(R Z4579 u124 124),Z7721,(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),(R Z5151 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z5806 u114 114),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3471,(R Z6874 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z615,(R (R Z4787 u78 78) u102 102),Z615,Z615⟩,⟨Z1553,(R Z5407 u114 114),Z1553,Z1553⟩,⟨(R (R Z2714 u114 114) u124 124),Z6094,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3737,Z7080,Z3737,Z3737⟩⟩,⟨⟨Z758,(R (R Z4890 u78 78) u114 114),Z758,Z758⟩,⟨(R u68 Z1848 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2896 128),Z6402,(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨(R Z3994 u78 78),(R Z7297 u94 94),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4010 u78 78),(R Z7310 u94 94),(R u1 Z10 1)⟩,⟨(R u96 Z790 96),(R (R Z4895 u78 78) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1859 68),Z5550,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2905 128),Z6425,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z176 1),Z4312,(R Z7502 u94 94),(R u1 Z176 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5021,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2178,(R Z5720 u103 103),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4600 u114 114),(R Z7736 u94 94),(R u65 Z424 65)⟩,⟨Z1305,(R Z5162 u124 124),Z1305,Z1305⟩,⟨(R u48 (R u47 Z2406 47) 48),Z5812,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3493,(R Z6897 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z641,(R Z4794 u78 78),Z641,Z641⟩,⟨(R (R Z1578 u23 23) u32 32),Z5414,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u53 Z2721 53),Z6118,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3759,Z7090,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4050,(R Z7379 u46 46),(R u65 Z30 65)⟩,⟨Z888,Z4919,Z888,Z888⟩,⟨(R u47 Z1982 47),Z5582,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2935 121),Z6514,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z248,(R Z4378 u103 103),Z7534,Z248⟩,⟨Z1125,Z5053,Z1125,Z1125⟩,⟨Z2223,(R Z5743 u103 103),Z2223,Z2223⟩,⟨(R u128 Z3242 128),(R Z6769 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4682 u114 114) u124 124),(R Z7787 u46 46),(R Z488 u78 78)⟩,⟨Z1346,Z5192,Z1346,Z1346⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z5859 u114 114),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3564,Z6930,Z3564,Z3564⟩⟩,⟨⟨Z664,(R (R Z4815 u78 78) u103 103),Z664,Z664⟩,⟨(R u96 Z1649 96),(R (R Z5456 u91 91) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2742 117),Z6206,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3809,(R Z7132 u94 94),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4108,Z7426,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z950 87),(R Z4967 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5668 u102 102),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),Z6578,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4505 u102 102),(R Z7643 u94 94),(R Z329 u103 103)⟩,⟨(R u87 Z1179 87),(R (R Z5090 u91 91) u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2256,Z5760,Z2256,Z2256⟩,⟨Z3353,Z6801,Z3353,Z3353⟩⟩,⟨⟨(R Z545 u91 91),(R Z4735 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1431 96),(R Z5359 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2635,Z5970,Z2635,Z2635⟩,⟨Z3596,(R Z6999 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4848 u78 78) u102 102),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1729,(R (R Z5485 u91 91) u124 124),Z1729,Z1729⟩,⟨(R u53 Z2759 53),Z6274,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3861,Z7190,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4176,(R Z7451 u94 94),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z5001 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2128 121),(R (R Z5697 u102 102) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),(R Z6658 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4547 u103 103),(R Z7683 u46 46),(R u68 Z371 68)⟩,⟨Z1235,(R Z5134 u102 102),Z1235,Z1235⟩,⟨Z2330,Z5785,Z2330,Z2330⟩,⟨Z3422,(R (R Z6844 u46 46) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4756 u78 78) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,Z5386,Z1505,Z1505⟩,⟨Z2673,Z6042,Z2673,Z2673⟩,⟨Z3675,Z7062,Z3675,Z3675⟩⟩,⟨⟨Z739,(R Z4871 u78 78),Z739,Z739⟩,⟨Z1818,(R Z5523 u102 102),Z1818,Z1818⟩,⟨(R u117 Z2843 117),(R Z6336 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3884,(R Z7251 u94 94),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4026 u78 78) u114 114),(R Z7339 u46 46),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4899 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R Z5556 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),(R Z6454 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4328 u91 91) u103 103),Z7513,(R u65 Z206 65)⟩,⟨Z1076,Z5027,Z1076,Z1076⟩,⟨Z2185,(R Z5724 u103 103),Z2185,Z2185⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6740,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4610 u124 124),(R Z7746 u94 94),(R u65 Z431 65)⟩,⟨Z1314,(R Z5178 u114 114),Z1314,Z1314⟩,⟨(R u48 (R u47 Z2410 47) 48),Z5816,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨(R Z647 u78 78),(R Z4798 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 (R u87 Z1587 87) 96),(R (R Z5428 u91 91) u124 124),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨(R u53 Z2726 53),Z6138,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,Z7112,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,Z7386,(R u65 Z34 65)⟩,⟨Z901,Z4942,Z901,Z901⟩,⟨Z2030,Z5586,Z2030,Z2030⟩,⟨(R u121 Z2939 121),(R Z6534 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z257,(R Z4398 u114 114),Z7576,Z257⟩,⟨(R u87 Z1158 87),Z5074,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2235,(R (R Z5747 u103 103) u124 124),Z2235,Z2235⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6779,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z512,Z4693,(R Z7838 u46 46),Z512⟩,⟨Z1363,(R Z5319 u91 91),Z1363,Z1363⟩,⟨Z2507,Z5864,Z2507,Z2507⟩,⟨Z3574,Z6937,Z3574,Z3574⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4823 u78 78) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u117 Z2747 117),(R Z6220 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3828,(R Z7141 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4116,Z7432,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4974,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2089 57),(R Z5672 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z6602,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4512 u102 102),(R (R Z7648 u46 46) u94 94),(R u4 Z340 4)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5100 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2272,(R Z5765 u124 124),Z2272,Z2272⟩,⟨Z3373,(R Z6819 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4740 u78 78) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R (R Z5367 u103 103) u114 114),Z1450,Z1450⟩,⟨Z2648,Z5986,Z2648,Z2648⟩,⟨Z3609,Z7007,Z3609,Z3609⟩⟩,⟨⟨Z719,(R (R Z4854 u78 78) u103 103),Z719,Z719⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5495 u91 91) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u53 Z2763 53),Z6294,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3868,Z7194,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4188,Z7456,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z5006 u103 103) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2151,(R Z5703 u102 102),Z2151,Z2151⟩,⟨(R u121 Z3037 121),(R Z6674 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4552 u103 103),(R Z7692 u94 94),(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),(R Z5139 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,(R Z5793 u124 124),Z2346,Z2346⟩,⟨Z3428,(R Z6852 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z590 68),(R Z4763 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,(R Z5391 u114 114),Z1509,Z1509⟩,⟨Z2680,Z6058,Z2680,Z2680⟩,⟨Z3707,Z7071,Z3707,Z3707⟩⟩,⟨⟨Z748,(R Z4875 u78 78),Z748,Z748⟩,⟨(R u4 Z1828 4),(R Z5531 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2878,(R Z6362 u94 94),Z2878,Z2878⟩,⟨(R Z3976 u78 78),Z7259,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u78 78),(R Z7353 u94 94),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4903 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),(R Z5563 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2927 57),Z6474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4354 u91 91),Z7520,(R u65 Z214 65)⟩,⟨Z1090,Z5035,Z1090,Z1090⟩,⟨Z2189,(R (R Z5729 u103 103) u124 124),Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),Z6746,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z459,Z4618,(R Z7757 u94 94),Z459⟩,⟨Z1328,(R Z5182 u114 114),Z1328,Z1328⟩,⟨(R u47 Z2415 47),Z5834,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3530,Z6912,Z3530,Z3530⟩⟩,⟨⟨Z651,(R (R Z4804 u78 78) u91 91),Z651,Z651⟩,⟨(R u87 Z1594 87),(R (R Z5444 u91 91) u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u53 Z2732 53),(R Z6156 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,Z7120,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4082,(R Z7401 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u114 114),Z4951,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u48 Z2038 48),(R (R Z5658 u102 102) u103 103),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2943 121),(R Z6548 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4416,(R Z7588 u94 94),(R (R Z280 u78 78) u102 102)⟩,⟨(R u87 Z1165 87),Z5079,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2239,(R (R Z5751 u103 103) u124 124),Z2239,Z2239⟩,⟨Z3321,Z6784,Z3321,Z3321⟩⟩,⟨⟨Z518,Z4718,Z518,Z518⟩,⟨Z1397,(R Z5329 u103 103),Z1397,Z1397⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5870 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3582,Z6944,Z3582,Z3582⟩⟩,⟨⟨Z707,(R (R Z4839 u78 78) u102 102),Z707,Z707⟩,⟨(R u65 Z1689 65),(R (R Z5467 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),Z6238,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3835,(R Z7163 u46 46),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4127,Z7438,(R u4 Z145 4)⟩,⟨(R u4 Z982 4),Z4978,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2112 121),(R Z5678 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),(R Z6616 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4530 u103 103) u114 114),Z7658,(R u4 Z347 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5106,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R Z2292 u124 124),(R Z5775 u114 114),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3382,(R Z6829 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z561 4),(R Z4746 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R Z5371 u103 103),Z1473,Z1473⟩,⟨Z2661,Z6002,Z2661,Z2661⟩,⟨Z3639,Z7038,Z3639,Z3639⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4858 u78 78) u103 103),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1787,(R (R Z5500 u91 91) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2807 53),(R Z6310 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3876,Z7200,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4274,Z7466,(R u68 Z168 68)⟩,⟨Z1018,(R Z5010 u103 103),Z1018,Z1018⟩,⟨(R Z2162 u46 46),(R Z5707 u102 102),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3073 u64 64),Z6714,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4574,Z7700,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5146 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z5803 u114 114),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3458,Z6869,Z3458,Z3458⟩⟩,⟨⟨Z603,(R Z4767 u78 78),Z603,Z603⟩,⟨Z1519,(R Z5403 u114 114),Z1519,Z1519⟩,⟨Z2698,Z6078,Z2698,Z2698⟩,⟨Z3729,Z7076,Z3729,Z3729⟩⟩,⟨⟨(R Z755 u111 111),(R Z4881 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1836 4),(R (R Z5536 u103 103) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2885 u64 64),Z6382,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨(R Z3987 u78 78),(R Z7279 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u78 78),(R Z7360 u94 94),(R u65 Z26 65)⟩,⟨Z864,(R Z4909 u102 102),Z864,Z864⟩,⟨(R Z1946 u46 46),(R (R Z5574 u114 114) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6494 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z228,(R Z4364 u91 91),(R Z7526 u94 94),Z228⟩,⟨Z1101,(R Z5046 u114 114),Z1101,Z1101⟩,⟨Z2198,(R (R Z5739 u103 103) u114 114),Z2198,Z2198⟩,⟨(R u128 Z3198 128),Z6758,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z466,(R Z4638 u124 124),Z7771,Z466⟩,⟨Z1338,Z5188,Z1338,Z1338⟩,⟨(R u47 Z2420 47),(R (R Z5854 u114 114) u124 124),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨Z657,(R (R (R Z4810 u78 78) u91 91) u124 124),Z657,Z657⟩,⟨(R u96 Z1638 96),(R (R Z5452 u91 91) u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2738 117),Z6186,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,Z7126,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4098 u114 114),Z7421,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z940 u23 23),(R (R Z4960 u91 91) u114 114),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5662 u102 102) u103 103),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2947 57),(R (R Z6554 u46 46) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4483 u102 102),(R Z7623 u46 46),(R Z304 u23 23)⟩,⟨(R u87 Z1174 87),(R Z5085 u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u48 Z2243 48),Z5756,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3337,Z6791,Z3337,Z3337⟩⟩,⟨⟨(R Z540 u91 91),(R Z4726 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1410,(R Z5337 u124 124),Z1410,Z1410⟩,⟨Z2582,Z5954,Z2582,Z2582⟩,⟨Z3589,(R Z6992 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z711,(R (R Z4844 u78 78) u102 102),Z711,Z711⟩,⟨Z1712,(R (R Z5478 u91 91) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2755 53),(R Z6254 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3854,(R Z7178 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4144 u102 102),(R Z7446 u94 94),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z4996 u102 102) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2121 121),(R (R Z5693 u102 102) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),(R Z6638 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4540 u103 103),Z7667,(R u68 Z361 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5113,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u47 Z2308 47),Z5779,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3413,(R Z6839 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z574 68),(R Z4750 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1496 u94 94),Z5378,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2667,Z6022,Z2667,Z2667⟩,⟨Z3649,Z7048,Z3649,Z3649⟩⟩,⟨⟨Z733,(R Z4864 u78 78),Z733,Z733⟩,⟨(R Z1813 u103 103),(R (R Z5507 u91 91) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2818 53),Z6322,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3880,Z7232,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4306,Z7477,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z5015 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2173,(R Z5715 u103 103),Z2173,Z2173⟩,⟨(R Z3078 u64 64),(R Z6727 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R Z7723 u46 46),(R u65 Z415 65)⟩,⟨Z1288,Z5153,Z1288,Z1288⟩,⟨(R u48 (R u47 Z2402 47) 48),Z5807,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3472,(R Z6879 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z637,(R (R Z4788 u78 78) u103 103),Z637,Z637⟩,⟨Z1565,Z5408,Z1565,Z1565⟩,⟨(R Z2715 u114 114),Z6102,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3738,Z7083,Z3738,Z3738⟩⟩,⟨⟨(R u48 Z762 48),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u68 Z1851 68),(R Z5540 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 Z2899 128),Z6406,(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨(R Z3996 u78 78),Z7298,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28871 ok28871)
