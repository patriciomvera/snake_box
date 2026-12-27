import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s33840 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 1144034160575987740) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 9371972927815693402198) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 140752253517844) (lf 1958119) (lf 1958119))) (node (node (lf 2885787659) (lf 139646432673799) (lf 2885787659) (lf 2885787659)) (node (lf 12148170915) (lf 1035922480349102124) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 1022424877619511318) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 114361827065936) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801122323) (lf 1144027563506122759) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 102262635135034) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297944780) (lf 127558584074344) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067261) (lf 990910677089189936) (lf 17249067261) (lf 17249067261))) (node (node (lf 12819112091) (lf 1144052852877934716) (lf 12819112091) (lf 12819112091)) (node (lf 98531217785703672605851654) (lf 981897974504915022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 6124994650483552600078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424565) (lf 120960775340120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 837764100167843978) (lf 810742498980167724) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232238784583) (lf 1135026961187274842) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248919729) (lf 103364160110614) (lf 17248919729) (lf 17248919729))) (node (node (lf 80999653353768227677749252) (lf 918833288956182580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 7896134304032744914996) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 124807858618438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023655) (lf 120960775880792) (lf 2023655) (lf 2023655))) (node (node (lf 1252047976952643590) (lf 139647037456468) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1135011022429913260) (lf 102262635233338) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913288357932668993614) (lf 1022435876628267088) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3260681) (lf 120958627856440) (lf 3260681) (lf 3260681))) (node (node (lf 3422855203) (lf 981883680853491740) (lf 3422855203) (lf 3422855203)) (node (lf 1646665) (lf 1144027563506270286) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971)) (lf 3440961))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 8043708252224643252268) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1144040757646000230) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 1153018271965249562) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 1035930177802911802) (lf 1140973581) (lf 1140973581)) (node (lf 12416606359) (lf 1035926877187604532) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348809) (lf 1022418281623388198) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 103365099634724) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 125353251864672) (lf 10268893333) (lf 10268893333)) (node (lf 21475344432) (lf 9298086866831360507980) (lf 21475344432) (lf 21475344432)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 118759873036376) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 1135009369000722460) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1035947767908483156) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 720658413683654676) (lf 1958091) (lf 1958091)) (lf 3457357))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 11142328850567661961254) (lf 963864886311043116) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027448465) (lf 1022424877082640398) (lf 14027448465) (lf 14027448465)) (node (lf 2056419) (lf 140747823890458) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 112156629106695) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 918836586618650682) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564262040) (lf 1022424879901212728) (lf 14564262040) (lf 14564262040)) (node (lf 9445872513900345131196) (lf 140752253665318) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404368996933625331722) (lf 126452763656294) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55531042086981) (lf 9371909871923351961676) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 120958896668684) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 8560262135479863541828) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 6443139100) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 138546787582036) (lf 14698520779) (lf 14698520779)) (node (lf 2072813) (lf 7969822183543728963604) (lf 2072813) (lf 2072813)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 139646433230876) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 1135024762164019286) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 747685509140365334) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 918828890909671468) (lf 10403029131) (lf 10403029131)) (node (lf 1466515) (lf 1144008871808794668) (lf 1466515) (lf 1466515)) (node (lf 12544308436063486623764) (lf 1044959918186889238) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 138554908639412) (lf 127555966599272) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83418980732527781374738436) (lf 119855693643860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 963872581281824826) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553297944780) (lf 1044959920871243838) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 1044956071641022512) (lf 3227907) (lf 3227907))) (node (node (lf 10403111055) (lf 963864884028997660) (lf 10403111055) (lf 10403111055)) (node (lf 118211393167559) (lf 1135020364117213262) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757367775272) (lf 103364831592462) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277113) (lf 127558113624158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7896044227642150830124) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 1144039658134208608) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638077617) (lf 972859989193064470) (lf 15638077617) (lf 15638077617))) (node (node (lf 774698310208405636) (lf 981883683739484212) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 981883680853753908) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 16846127264) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 127558114082920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429659287) (lf 117655797940229) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 1026922977675739194) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 124809066037336) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195149) (lf 882809993186279486) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 98964099989532) (lf 12013887651) (lf 12013887651)) (node (lf 7047028807) (lf 9371981930616901648462) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1153025967741452302) (lf 811083) (lf 811083)) (lf 3490115))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 9371873825534146887724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 124805308317708) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 120958896783386) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 102262634921991) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 9371972909123995729972) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332425) (lf 140752723427366) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915598884980) (lf 7969876235535350530084) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10805780629) (lf 138547391594592) (lf 10805780629) (lf 10805780629)) (node (lf 97322144410151951708749891) (lf 112156629172300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 990876589812301836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 127555966140510) (lf 3293463) (lf 3293463))) (node (node (lf 6641602578041397330052) (lf 981896874993221660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 125351037239380) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 747685509006147604) (lf 2056395) (lf 2056395)) (lf 3178833))) (node (node (node (lf 1384581) (lf 102263641554972) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 140752723230734) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 972868789715271718) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 1144026463994478597) (lf 3422773267) (lf 3422773267)) (node (lf 8120639529) (lf 7896134307331279798330) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844702937114) (lf 104466221916222) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 120958896963632) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 1144040757645852677) (lf 14698111115) (lf 14698111115)) (node (lf 125907571876035) (lf 9371927886321861476428) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777095) (lf 1153025967607234572) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326247) (lf 140750642462788) (lf 3326247) (lf 3326247))) (node (node (lf 7046766631) (lf 139646433132572) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 8412697199984778100822) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 120958896734228) (lf 15906676941) (lf 15906676941)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 1135033558256893980) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 119854821277786) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040927409) (lf 120957017702422) (lf 16040927409) (lf 16040927409))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 8043618184630142189620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 124809334964250) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 972885282389688388) (lf 8121147479) (lf 8121147479))) (node (node (lf 83572884127876) (lf 126450682986501) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 9371909862027747311674) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 124809335308356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 120958897029176) (lf 3416479) (lf 3416479))) (node (node (lf 87971266216078) (lf 94566053412892) (lf 87971266216078) (lf 87971266216078)) (node (lf 127007486173379) (lf 963883578008715342) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257833) (lf 140748226936846) (lf 15638257833) (lf 15638257833)) (lf 3391803))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 11068532857727317475340) (lf 8486340038001930223660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300559) (lf 139646433427552) (lf 114912858300559) (lf 114912858300559)) (node (lf 1071986469257216176) (lf 140747555454998) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 918828891648401540) (lf 1135006071070359604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 8043744285419708792884) (lf 134702322458773) (lf 134702322458773)) (node (lf 972895731106496662) (lf 17181925536) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496542763149099064) (lf 1153012775078117412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1761431) (lf 1144031962022789206) (lf 1761431) (lf 1761431)) (node (lf 8523341883) (lf 9298194943326812946490) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 140754334449752) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 140750240579646) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 927843783054671900) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 981902372551442516) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 990906276760911886) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293509))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 1026915279752036396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502292552) (lf 124807187365900) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056437) (lf 990899680496353306) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 1135009369000722439) (lf 11879456911) (lf 11879456911)) (node (lf 12013854871) (lf 9372080995515052818484) (lf 12013854871) (lf 12013854871)) (node (lf 103971162662587912732344344) (lf 138001327194160) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719069) (lf 1044956070835716132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14563942553) (lf 139647037456480) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 1135019264605585484) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 140748226920460) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 972881979425620030) (lf 3244315) (lf 3244315))) (node (node (lf 8412526040113757855876) (lf 963883575726948380) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167996995) (lf 139646433230932) (lf 5167996995) (lf 5167996995)) (node (lf 1941613) (lf 120957017686036) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 1646737) (lf 119852807454727) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 1035922479141093420) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1022424877485293588) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 855780696961564720) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 113258623828046) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 927843785873408058) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 114361826566224) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544365527102) (lf 1153025970023153712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 981886983751221386) (lf 138546787581957) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412634141899923931268) (lf 1026932873280389196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 1153035863212032012) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 120959567380550) (lf 3457325) (lf 3457325))) (node (node (lf 3825606697) (lf 1035945568885194780) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 9371927891819419615318) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1153025968144105492) (lf 15906480301) (lf 15906480301)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 1144052852273938460) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 9371972930014716657754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919785) (lf 846773497035620374) (lf 17248919785) (lf 17248919785))) (node (node (lf 7453250302387237781643) (lf 1135001673023848492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741415444) (lf 918833285667848244) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 48934106488855) (lf 124806919094328) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 120959567921222) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 9060679764) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 9298140900131284402234) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 1022435875957178438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 990899682509619256) (lf 3383707) (lf 3383707))) (node (node (lf 104463940632718) (lf 918833285130780700) (lf 104463940632718) (lf 104463940632718)) (node (lf 8486430125394151096454) (lf 9298140911126400680014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 846773496498749454) (lf 909421) (lf 909421)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 103915460059301) (lf 7896125292435443646508) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 1135032458745413732) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 990882088310046746) (lf 974965) (lf 974965))) (node (node (lf 13892722831) (lf 963872583899070522) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 9371909858729212428340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 1022424878559035428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007675) (lf 990893084097576996) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 119855827910746) (lf 5972893719) (lf 5972893719)) (node (lf 2089151) (lf 9372080998813587701818) (lf 2089151) (lf 2089151)) (node (lf 1876195) (lf 17181728862) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 140750643232836) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414891845003001860) (lf 102261024309276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1135024762163740756) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 120955809284110) (lf 1941707) (lf 1941707)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288653839) (lf 1144008871808499756) (lf 3288653839) (lf 3288653839)) (node (lf 12396644407632368042000) (lf 124805308334094) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056439) (lf 972862188216320026) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 112159112200268) (lf 14026940557) (lf 14026940557)) (node (lf 855785096216887446) (lf 8043699252721969889338) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311374549144) (lf 1044959919931719728) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104664527069) (lf 1153018272770555942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 32437539397643) (lf 1144039658604183652) (lf 32437539397643) (lf 32437539397643)) (node (lf 1613893) (lf 8412679180088710447180) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 846777894411108364) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 140750239809598) (lf 3490077) (lf 3490077))) (node (node (lf 11342766243) (lf 1135020364117164060) (lf 11342766243) (lf 11342766243)) (node (lf 6107521091) (lf 1144039658134208596) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 7010555462912068419604) (lf 8389501005) (lf 8389501005)) (lf 3539285))) (node (node (node (lf 7379454317793767374980) (lf 126450682527749) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840803) (lf 8486529189186280128556) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 140752723279892) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 103366442352696) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 113258624122958) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 981886979388637242) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820175514) (lf 14765490275) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445881521099734106302) (lf 1153030368069730352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279038238836817932) (lf 139646903238776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 1135019264605880396) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 140752253452300) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 120960238469200) (lf 3408175) (lf 3408175))) (node (node (lf 11879653543) (lf 119853210615836) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1135024762163822678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909415) (lf 990910675210141716) (lf 909415) (lf 909415)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 126450683084828) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1035945570093285462) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089199) (lf 140747421237268) (lf 2089199) (lf 2089199))) (node (node (lf 1812062219) (lf 139647037456412) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 9298194935630231552044) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1022425977131155478) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 118759873577048) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 1144027564110495822) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559979) (lf 1135009369000935482) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832845004) (lf 17181728956) (lf 14832845004) (lf 14832845004)) (node (lf 17249059068) (lf 972874282844225584) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805764239) (lf 837764092583575580) (lf 10805764239) (lf 10805764239)) (node (lf 98531217821732469624815622) (lf 113256140800078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 675618015739559950) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506485) (lf 140752254074968) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1144034160576233562) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906513073) (lf 140750106050582) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000833945388945089052676) (lf 98964972666932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702859493557) (lf 927840485727911988) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 124808529707088) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023639) (lf 118757993988184) (lf 2023639) (lf 2023639))) (node (node (lf 118207768879251) (lf 117654187327493) (lf 118207768879251) (lf 118207768879251)) (node (lf 138551150198964) (lf 1135009369001033786) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018385) (lf 124809335406672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293449) (lf 1044956072177893432) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 98962489376796) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 9298185947122674466894) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1153022669206519822) (lf 909411) (lf 909411)) (lf 3522881))) (node (node (node (lf 1171591) (lf 3539321) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 927836087681400876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 9372081023002843512934) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974931) (lf 846777895350632474) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 1035930177937129530) (lf 3288473615) (lf 3288473615)) (node (lf 12819308711) (lf 98964100350004) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769431) (lf 103365233893414) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 140750106165284) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 126452897726560) (lf 10805780631) (lf 10805780631)) (node (lf 21475295280) (lf 9371873843126332932172) (lf 21475295280) (lf 21475295280)) (node (lf 59930430971941) (lf 846758103201513484) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211543) (lf 140751985410136) (lf 3211543) (lf 3211543))) (node (node (lf 125905692598437) (lf 1144016568389681180) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 119854821228628) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 990874391325884436) (lf 1958059) (lf 1958059)) (lf 3490125))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 11142328850567661961230) (lf 9298122878036193493036) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14027432137) (lf 1022435872199081998) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 120957286219812) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 112159112495180) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 9298077849736501100602) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 124809335210040) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 1153022671488221232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 1135033558256893957) (lf 12550627475) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 981896875395989580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 103363489021964) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 1153040265016705092) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 125351037141020) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 139646433427540) (lf 13758980235) (lf 13758980235)) (node (lf 1941709) (lf 990893083023835156) (lf 1941709) (lf 1941709)) (lf 3178841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135032458745249820) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1144031961552978006) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 828750302433181718) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476770955) (lf 94566926155820) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 9372080991117006307372) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 124805308432410) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 17181409440) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 9060483156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 8486466146488078221370) (lf 102816351084699) (lf 102816351084699)) (node (lf 16913244364) (lf 1022425980218163268) (lf 16913244364) (lf 16913244364)) (node (lf 3260675) (lf 140752253747248) (lf 3260675) (lf 3260675))) (node (node (lf 12819062935) (lf 981879282806915100) (lf 12819062935) (lf 12819062935)) (node (lf 127007486189767) (lf 1144027563506171982) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757233557544) (lf 936836692953399310) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309881) (lf 17181671518) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 11068532859376786292772) (lf 8043618180232095678508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232104501263) (lf 126451891093600) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248690353) (lf 1153040261929697302) (lf 17248690353) (lf 17248690353))) (node (node (lf 918813498284261508) (lf 1026919680013271092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 98962489638964) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 15235022942) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 17181671584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237139) (lf 117656670634070) (lf 1237139) (lf 1237139)) (node (lf 516155) (lf 9298185936127558189114) (lf 516155) (lf 516155)) (node (lf 193520556818512) (lf 1044959922616074328) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244301) (lf 972881985733853246) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 1135006070465789980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 1135020364117508174) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1153029266276384782) (lf 811051) (lf 811051)) (lf 3178821))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 6936768500368374268044) (lf 963864884029325356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1022407284762116108) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 103364428546074) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 102263642062906) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1035926878395613236) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769429) (lf 1022418282294476848) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915598884972) (lf 990910676283883556) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12416393365) (lf 139646433230853) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 1026932871938080844) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 103364831576076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 17181409374) (lf 3326231) (lf 3326231))) (node (node (lf 8412490009117514285188) (lf 112156629106716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 126450683084884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056363) (lf 828750302298963988) (lf 2056363) (lf 2056363)) (lf 3244369))) (node (node (node (lf 1646725) (lf 117653515763717) (lf 1646725) (lf 1646725)) (node (lf 401453) (lf 981879284820557868) (lf 401453) (lf 401453)) (node (lf 5839167571) (lf 140754333843470) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 120957420437542) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1144026464464650316) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 8043708259921224646714) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 107764756799556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529118) (lf 103365904941104) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698373275) (lf 1144040758115811430) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311491) (lf 112158239883340) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 7969876222341210996748) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 990906280519008326) (lf 3375405) (lf 3375405))) (node (node (lf 3288670245) (lf 981902372551442460) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 8486484176279750525014) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 103364025892884) (lf 15906676909) (lf 15906676909)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 483371) (lf 1144040757645852700) (lf 483371) (lf 483371)) (node (lf 8707854109071898132676) (lf 1135026961187078234) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 87970997321750) (lf 17248936145) (lf 17248936145))) (node (node (lf 13624270987) (lf 1026915282100977708) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 837768493180338228) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775721031) (lf 124805576917028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 120959433703492) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 126452763508820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224218816401005428890) (lf 981886979791339578) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001999) (lf 124807723860036) (lf 53332690001999) (lf 53332690001999)) (node (lf 3449251) (lf 103366441812024) (lf 3449251) (lf 3449251))) (node (node (lf 104464343318678) (lf 1135001672419213340) (lf 104464343318678) (lf 104464343318678)) (node (lf 127008023044291) (lf 9298122896727891165262) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 1153011674090078222) (lf 15638241481) (lf 15638241481)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 837764096744439852) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 1144052852273938528) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153052362329948336) (lf 103364831690778) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 963869282746941492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068054) (lf 1022413883442593828) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1024123) (lf 846773497975144484) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1144031961552699399) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 9371981919621785370682) (lf 1564859) (lf 1564859)) (node (lf 843875) (lf 127558584336488) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 972885284268736580) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 102260219002908) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 117654187327572) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 1153035863346249742) (lf 1958125) (lf 1958125)) (lf 3342661))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 1035922479140995116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396576851988690042896) (lf 1022424876948422668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 990906277566218266) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 1135009369739460666) (lf 14026940559) (lf 14026940559)) (node (lf 12819161239) (lf 7600977394952135344186) (lf 12819161239) (lf 12819161239)) (node (lf 103972048106303450790821912) (lf 1022424879364341808) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304224719037) (lf 140752253648932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14564139161) (lf 125353252028516) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 1144026463994544204) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 846773496364531724) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277083) (lf 1153040264614051902) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 981897974504865820) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1035953265466703956) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 140748226986004) (lf 8389501029) (lf 8389501029)) (lf 3424597))) (node (node (node (lf 1384601) (lf 8926265372) (lf 1384601) (lf 1384601)) (node (lf 97318323159184) (lf 94566053838892) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586579) (lf 124809334915092) (lf 6107586579) (lf 6107586579)) (node (lf 8121131093) (lf 972874287273410608) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 963883579015348302) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 9298086856935755857978) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510733373595) (lf 124808529936464) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457101795695841518534718) (lf 7969876242132420296752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15944730714125) (lf 138547391594616) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 9371972922318135263308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 990910674673270796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 140750776680518) (lf 3506477) (lf 3506477))) (node (node (lf 7046832169) (lf 117655797940252) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1026938369496318038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 990899680093700116) (lf 1957999) (lf 1957999)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 7896017206044386557996) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1035947769116541018) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 990888685111476246) (lf 15906709713) (lf 15906709713))) (node (node (lf 1155085) (lf 1135001673158066220) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 7896125296833490157620) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 12617777251) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 108862389338182) (lf 17114783959) (lf 17114783959))) (node (node (lf 1252013892092182534) (lf 139646433132549) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 139100906021037) (lf 9371927876426256826426) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 124809335324742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 990906279579484216) (lf 3178761) (lf 3178761))) (node (node (lf 10805772432) (lf 927840484519739420) (lf 10805772432) (lf 10805772432)) (node (lf 8486466154191170060422) (lf 9371927887421373104206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 7969786151448175050766) (lf 893027) (lf 893027)) (lf 3350935))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 918828888426643500) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1144039658134372452) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 990883187821690906) (lf 958563) (lf 958563))) (node (node (lf 13892706443) (lf 102263507648570) (lf 13892706443) (lf 13892706443)) (node (lf 9002857884217955877012) (lf 981883681256456244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 124809335046180) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1153022670682914852) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 4228325425) (lf 927853679062138956) (lf 4228325425) (lf 4228325425)) (node (lf 1892579) (lf 140753059471464) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 140750777450566) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499043) (lf 1026922976333217820) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1144031961552699476) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 140752253468686) (lf 1941675) (lf 1941675)) (lf 3342663))) (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 4228259855) (lf 8043744281021662281772) (lf 4228259855) (lf 4228259855)) (node (lf 14027448525) (lf 1022407284896333838) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 1153040262198132762) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 963882479503720524) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270054) (lf 918836585008037946) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564376728) (lf 140754334122032) (lf 14564376728) (lf 14564376728)) (node (lf 139104664395965) (lf 140750106181670) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 50031738724379) (lf 1144039658134208519) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 8486466156383682871372) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 990893082486964236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 7969930296323065118788) (lf 3522845) (lf 3522845))) (node (node (lf 15503532199) (lf 1144027563506122780) (lf 15503532199) (lf 15503532199)) (node (lf 6107521035) (lf 126451891093588) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 990888684977258516) (lf 8389500973) (lf 8389500973)) (lf 3359063))) (node (node (node (lf 1138699) (lf 126452897726492) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 1026915281094344748) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 124805308399638) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 120958628397112) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1135020364721520718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 102261024522298) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 15235514556) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619838) (lf 7969930285327948841008) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 156132597465100) (lf 139646433427463) (lf 156132597465100) (lf 156132597465100)) (node (lf 47834057990211) (lf 1144026463994839116) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755045) (lf 140746884366348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 1044956073788506192) (lf 3457327) (lf 3457327))) (node (node (lf 12416524455) (lf 1035947767908483100) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 1144031961552781398) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 972858889681436692) (lf 8523735119) (lf 8523735119)) (lf 3375457))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 8053850140) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301381) (lf 9298194958719975735382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 990876590483390486) (lf 1958095) (lf 1958095))) (node (node (lf 5033385995) (lf 810742499852582956) (lf 5033385995) (lf 5033385995)) (node (lf 1532083) (lf 9371981911925203976236) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486623812) (lf 1022435872735952918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 14765490336) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 117656670355540) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559963) (lf 1144016568389894202) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913244378) (lf 17181925564) (lf 16913244378) (lf 16913244378)) (node (lf 3162371) (lf 1153040263674527792) (lf 3162371) (lf 3162371))) (node (node (lf 12819112087) (lf 927836086473162780) (lf 12819112087) (lf 12819112087)) (node (lf 98531217821735768226848774) (lf 1026933971449708622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 1153003977508569102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522869) (lf 140751984640088) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 7527109346167288709164) (lf 24741897609229) (lf 24741897609229)) (node (lf 61029271347279) (lf 9372081016405773746266) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248886993) (lf 1153029266813255702) (lf 17248886993) (lf 17248886993))) (node (node (lf 81000834017446539126980612) (lf 98961684070407) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 9371873829932193398836) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 124809066578008) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 140751985180760) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1253527) (lf 117654187327495) (lf 1253527) (lf 1253527)) (node (lf 138551150198956) (lf 1144016568389992506) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401457315920) (lf 140752723771472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 140752253812792) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1026919677798285340) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 9371972923417646891086) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 140750105985038) (lf 909387) (lf 909387)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 8412643133699505373228) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 1144052852273938552) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974899) (lf 990893083426488346) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 102262634921989) (lf 5435957263) (lf 5435957263)) (node (lf 12819308695) (lf 1135006070466150452) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348761) (lf 1022424878693253158) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756268) (lf 990896382632509476) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 8926462048) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 963882476215369804) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 14765490270) (lf 3227927) (lf 3227927))) (node (node (lf 125906229469349) (lf 112155823800348) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1135026961187029076) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 1153003977911222292) (lf 1859787) (lf 1859787)) (lf 3440975))) (node (node (node (lf 1187973) (lf 98964972404764) (lf 1187973) (lf 1187973)) (node (lf 11142328850567661928462) (lf 9371909854331165917228) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027432081) (lf 124809334865934) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 140748495519780) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9371864826031473524794) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 1044959920468590648) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445872513899808129212) (lf 855787295105073200) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111123) (lf 1135033558256893959) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 981896877006602316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 140750105968652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 120959433162820) (lf 3211559) (lf 3211559))) (node (node (lf 3288670247) (lf 8053751836) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 1144052852273938516) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 855787293226024980) (lf 1941677) (lf 1941677)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 368683) (lf 1144039658134208540) (lf 368683) (lf 368683)) (node (lf 121509793800333) (lf 9372081014206750490710) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 882793497961725974) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624254603) (lf 963864887317676076) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 837768492375031860) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 103364428587034) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 120959031050302) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 125353251864660) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029098) (lf 963872582892437562) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 1022431477776384068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293443) (lf 140749300285488) (lf 3293443) (lf 3293443))) (node (node (lf 12819062927) (lf 94564442800156) (lf 12819062927) (lf 12819062927)) (node (lf 127008023060679) (lf 8043744299713359953998) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 972865489972428814) (lf 15638257893) (lf 15638257893)) (node (lf 3326265) (lf 140753059414120) (lf 3326265) (lf 3326265)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 90673421184014633310388236) (lf 837764095133827116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465414) (lf 1144040757645852768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153052362330144976) (lf 120956346155030) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7527046280383705464964) (lf 98964972961844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 98964100251700) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 127558583844968) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 17181179998) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14429642899) (lf 117656804851798) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 9371972912422530613306) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457315920) (lf 140751984681048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260685) (lf 120959031279678) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 1144013269854748700) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1144027563506466894) (lf 5973286981) (lf 5973286981)) (node (lf 1007659) (lf 990900779202691086) (lf 1007659) (lf 1007659)) (lf 3195205))) (node (node (node (lf 204805) (lf 3416479) (lf 204805) (lf 204805)) (node (lf 8707709976289488486564) (lf 981879282807242796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 792710506875322380) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 140750106083354) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 1135009369000722437) (lf 9731956877) (lf 9731956877)) (node (lf 12819259559) (lf 9371981916323250487348) (lf 12819259559) (lf 12819259559)) (node (lf 53332287332377) (lf 103365904982064) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065756268) (lf 1153040262869221412) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 139646903238752) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 1035940071327039564) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 936836692819181580) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162395) (lf 140753059151976) (lf 3162395) (lf 3162395))) (node (node (lf 8412526037914533249156) (lf 112158239719452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 8053850196) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 103364831641620) (lf 1663147) (lf 1663147)) (lf 3260753))) (node (node (node (lf 1253521) (lf 117653515763719) (lf 1253521) (lf 1253521)) (node (lf 401425) (lf 9371927868729675431980) (lf 401425) (lf 401425)) (node (lf 6107603027) (lf 124805308383252) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 140748629737510) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1144026463994478599) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 927843784262795322) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 124807724630084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 140750106263600) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073868947) (lf 1144040757645852679) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840344261) (lf 1135019264605683788) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 990899679556829196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391789) (lf 1153035867104346182) (lf 3391789) (lf 3391789))) (node (node (lf 3825541157) (lf 117654187327516) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 981902374564741206) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 140750106034196) (lf 16980484301) (lf 16980484301)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 352267) (lf 138546787581980) (lf 352267) (lf 352267)) (node (lf 8117504253868195217548) (lf 1144034160576036954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936113) (lf 1153011674626949142) (lf 17248936113) (lf 17248936113))) (node (node (lf 11476885643) (lf 1035922481221517356) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530132) (lf 8486340042399976734772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 65427317923927) (lf 124805711134758) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 140750643003460) (lf 8523800663) (lf 8523800663))) (node (node (lf 98966046916740) (lf 8926462036) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227823600260169882) (lf 8486484160886587736122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 1044959921273897028) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 140750106329144) (lf 3514795) (lf 3514795))) (node (node (lf 104464343318670) (lf 1144008871808172060) (lf 104464343318670) (lf 104464343318670)) (node (lf 127008023109831) (lf 9371909873022863589454) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 747675609777618958) (lf 15638241449) (lf 15638241449)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 9371783753541599313964) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858267791) (lf 9298194966416557129828) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153052362061512880) (lf 120957017735194) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5301739535) (lf 1144013270459334708) (lf 5301739535) (lf 5301739535)) (node (lf 9002857885867424759972) (lf 963869284357554228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 103365099675684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7010555471708161441828) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 1135009369001230394) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 17181728988) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 120959433932868) (lf 3260687) (lf 3260687))) (node (node (lf 88253503491431971867082756) (lf 963872580610506780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 1035945568885194836) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 972855591146553358) (lf 1941731) (lf 1941731)) (lf 3162439))) (node (node (node (lf 335897) (lf 3539325) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 94566053740588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 124809334849548) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 1153035864151556122) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1144016568860000314) (lf 10805715085) (lf 10805715085)) (node (lf 16577454231) (lf 918836584202731578) (lf 16577454231) (lf 16577454231)) (node (lf 103972048137830297584074776) (lf 124809335144496) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304224653501) (lf 140748494979108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7969822190145161576596) (lf 125352379449351) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161633475) (lf 8043744298613848326220) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 990888684440387596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375389) (lf 120959030509630) (lf 3375389) (lf 3375389))) (node (node (lf 6912532515) (lf 113256140750876) (lf 6912532515) (lf 6912532515)) (node (lf 5167996939) (lf 125352379449428) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 846766899831537684) (lf 7315693645) (lf 7315693645)) (lf 3473749))) (node (node (node (lf 1646745) (lf 9060483100) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1135001672419639340) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1044959918052671508) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 120958091526192) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 113258623926350) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9371873833230728282170) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 118759873077336) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358953151) (lf 1153029268558086192) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 156132597514260) (lf 138546787581959) (lf 156132597514260) (lf 156132597514260)) (node (lf 1026932878448541828) (lf 9298194953222417596492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 1153040261258608652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 972891875030270032) (lf 3522861) (lf 3522861))) (node (node (lf 7046897705) (lf 1135024762163740700) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1035945568885276758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 990906277163565076) (lf 8523735143) (lf 8523735143)) (lf 3162463)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 810742497369554988) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 9298194960918998990938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709681) (lf 1153018271696814102) (lf 15906709681) (lf 15906709681))) (node (node (lf 24740957921293) (lf 1144008872278605868) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995749) (lf 918833286473154612) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 15235252384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 120960239009872) (lf 2089207) (lf 2089207))) (node (node (lf 10256777027746147745798) (lf 139646903238740) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 139100905971885) (lf 1026922976333529146) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 124807858077766) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 98961684070428) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 113257751511118) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 990888684574605326) (lf 1007725) (lf 1007725)) (lf 3375425))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 9371864818334892130348) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 9372081021903331885156) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958547) (lf 846773497304055834) (lf 958547) (lf 958547))) (node (node (lf 927820697673220230) (lf 102263641866298) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 9371927873127721943092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1044959919126413348) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 855787294299766820) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 1135026961187028999) (lf 5972893717) (lf 5972893717)) (node (lf 175926021652528) (lf 7896134317226884448332) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859779) (lf 720654015100207116) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 972891881338503248) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565667) (lf 1035930175722176540) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 119853210615892) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 140747018584078) (lf 1958115) (lf 1958115)) (lf 3375437))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 4228177935) (lf 963864884700430380) (lf 4228177935) (lf 4228177935)) (node (lf 114912858316945) (lf 1022418280012775438) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 120956614590490) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 112156629106693) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270038) (lf 8412634134196832010298) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311374549144) (lf 103366441852984) (lf 119311374549144) (lf 119311374549144)) (node (lf 139104127525053) (lf 855775194974240806) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 50031738707979) (lf 1144039658738401380) (lf 50031738707979) (lf 50031738707979)) (node (lf 55531042021443) (lf 963882478497087564) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 855787292689154060) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560226106682844512324) (lf 3178789) (lf 3178789))) (node (node (lf 15503515811) (lf 117653516222492) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 1135033558256894036) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 1153018271562596372) (lf 7315497005) (lf 7315497005)) (lf 3408215))) (node (node (node (lf 1006739467) (lf 8926461980) (lf 1006739467) (lf 1006739467)) (node (lf 1482931) (lf 9298185928430976794668) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1022407285433204758) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 140749837697080) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1135020364855738446) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1026922976333430842) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126020317460381850) (lf 12617277534) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118554302) (lf 990906279042613296) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797015) (lf 139647037456504) (lf 10805797015) (lf 10805797015)) (node (lf 56630687948871) (lf 9372081008709192351820) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 990873291411587086) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375413) (lf 140752254009424) (lf 3375413) (lf 3375413))) (node (node (lf 15637749927) (lf 119854821228572) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301387) (lf 1026938370838528086) (lf 121510062301387) (lf 121510062301387)) (node (lf 1040495) (lf 1153040261795479572) (lf 1040495) (lf 1040495)) (lf 3408225))))) (node (node (node (node (node (lf 548875) (lf 3375461) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 138546787385372) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 9371981935014948159574) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 738678309885607958) (lf 17114718439) (lf 17114718439))) (node (node (lf 9597722763) (lf 837764097616855084) (lf 9597722763) (lf 9597722763)) (node (lf 1466531) (lf 1135001672419835948) (lf 1466531) (lf 1466531)) (node (lf 12544182333624451366932) (lf 124804636852246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443547829) (lf 12617777246) (lf 16443547829) (lf 16443547829))) (node (node (lf 83417800140907063963435012) (lf 117656804573268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944780) (lf 1022424880303865918) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195139) (lf 120958090985520) (lf 3195139) (lf 3195139))) (node (node (lf 12819112079) (lf 94563637493788) (lf 12819112079) (lf 12819112079)) (node (lf 113812943986883) (lf 113257751412814) (lf 113812943986883) (lf 113812943986883)) (node (lf 108807751456828358694338600) (lf 990876589946519566) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 1153049062452035672) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 837764094328520748) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 125352379449440) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248886961) (lf 1153030366324899862) (lf 17248886961) (lf 17248886961))) (node (node (lf 112711552835723) (lf 963869285364187188) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 963869282075836468) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 15235514528) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 14765260894) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429659287) (lf 117656804655190) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149804) (lf 8486529196882861523002) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457315920) (lf 124809335472216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178765) (lf 140749837156408) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1035926877187244060) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 9298194954321929224270) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 855762000834707470) (lf 909355) (lf 909355)) (lf 3457347))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 130304812916909) (lf 9298086849239174463532) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 16845865059) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811091) (lf 972880883940524058) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 102263507845178) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 1144013269855109172) (lf 16577454265) (lf 16577454265)) (node (lf 66526426882073) (lf 1044959919260631078) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711436586065756268) (lf 1153025969217847332) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 9060679776) (lf 14563877015) (lf 14563877015)) (node (lf 5033746499) (lf 981896874993287244) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 990874390789013516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 17181671612) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 963882476215304220) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 1144034160575987796) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 990876590349172756) (lf 1859755) (lf 1859755)) (lf 3457359))) (node (node (node (lf 1253509) (lf 98965106622492) (lf 1253509) (lf 1253509)) (node (lf 11142328850567259275278) (lf 981879283209945132) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 941365585509941392) (lf 1044959917650018318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 103365234393126) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1135019265344110668) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 927843783457488954) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002650) (lf 140752723574840) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9335178535360133824700) (lf 972880885416919088) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 9298140910026889052236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 990896381021896716) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 140752253911108) (lf 3309863) (lf 3309863))) (node (node (lf 3825541159) (lf 138546787287068) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 981902372954128470) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 972880883537870868) (lf 16980484325) (lf 16980484325)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3020251171) (lf 126451891093532) (lf 3020251171) (lf 3020251171)) (node (lf 130305886822541) (lf 1026940568519573594) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 972865490509299734) (lf 16040927441) (lf 16040927441))) (node (node (lf 10403045515) (lf 94566926254124) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 7896044232040197341236) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1022424877887946778) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 140750240350270) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 125353386082388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 9298122885732774887482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034767) (lf 1022435875822960708) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326211) (lf 936852088934760504) (lf 3326211) (lf 3326211))) (node (node (lf 12819030159) (lf 1026915279751708700) (lf 12819030159) (lf 12819030159)) (node (lf 118211393151171) (lf 963883576398102606) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257865) (lf 120957017636878) (lf 15638257865) (lf 15638257865)) (node (lf 3359035) (lf 140753058463838) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 11068532859376786292748) (lf 8412553061706957799468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300615) (lf 138546787582048) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153052362330144944) (lf 140752253534230) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 918828891447050372) (lf 98964099989511) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460757) (lf 1144013269855010868) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108004270019068102) (lf 17181728928) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543862660726840) (lf 140753058922600) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14429642899) (lf 1135024762902249558) (lf 14429642899) (lf 14429642899)) (node (lf 1040447) (lf 1035930176930496570) (lf 1040447) (lf 1040447)) (node (lf 193520556769360) (lf 140752723837016) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162383) (lf 1044939579771912254) (lf 3162383) (lf 3162383))) (node (node (lf 55528357404707) (lf 918836583665713180) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047028805) (lf 9372081009808703979598) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 1153030365788028942) (lf 614443) (lf 614443)) (lf 3227973))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 94564443127852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 103363489062924) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 990896381961420826) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 12819259543) (lf 1144013269855305780) (lf 12819259543) (lf 12819259543)) (node (lf 66526426865737) (lf 124807187660848) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915598835820) (lf 120957285679140) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416458905) (lf 139646433230855) (lf 12416458905) (lf 12416458905)) (node (lf 14161584323) (lf 112158239785036) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 120957017620492) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 990910678028714046) (lf 3195163) (lf 3195163))) (node (node (lf 8412526040113556504708) (lf 1144026463994478620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 138546787385428) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 972865490375082004) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375445))) (node (node (node (lf 1384593) (lf 119852807454725) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 1026915279752134700) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 103364025933844) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 103365905481776) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1144026464598868044) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 8486430117691059191866) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 108864268427334) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902398014) (lf 855780692532379696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073868939) (lf 1144040758250029158) (lf 120409073868939) (lf 120409073868939)) (node (lf 918844288368394372) (lf 1144026463994642508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 990906276626694156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 1153040265150922822) (lf 3440941) (lf 3440941))) (node (node (lf 7046766629) (lf 1026938369496236060) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 9298140915524447191126) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 990896381558767636) (lf 16980484269) (lf 16980484269)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 139646433427484) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 9298185953719744233562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040730801) (lf 1153012774138593302) (lf 16040730801) (lf 16040730801))) (node (node (lf 13624369291) (lf 94566926450732) (lf 13624369291) (lf 13624369291)) (node (lf 11363716796102272647188) (lf 9371783757939645825076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775720983) (lf 124806382223408) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 972886381901316166) (lf 7986798679) (lf 7986798679))) (node (node (lf 98966248267908) (lf 8053751815) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399665325) (lf 981886981401952314) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 140752723673156) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 1153025970560024632) (lf 3547567) (lf 3547567))) (node (node (lf 104464343285902) (lf 837768490630152220) (lf 104464343285902) (lf 104464343285902)) (node (lf 7896134315035445444742) (lf 981897974907617358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1049465172316979368) (lf 1153012773601722382) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506491))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 918828887621337132) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 9371981942711529554020) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153051262549885104) (lf 140748227035162) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 9961593089371192508422) (lf 102263507550266) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759956) (lf 9298122882434240004148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270018969750) (lf 124807187562532) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007707) (lf 1153018272636338212) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 119855693693018) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 1144016568390189114) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 17181925596) (lf 811043) (lf 811043)) (node (lf 3326223) (lf 107764756758596) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 981886979388424220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 117655797940308) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1153040261392826382) (lf 2056429) (lf 2056429)) (lf 3211591))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 4228259879) (lf 1135001672419541036) (lf 4228259879) (lf 4228259879)) (node (lf 12396644407632502259728) (lf 140752723214348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 990910675612794906) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1144016568994218042) (lf 11879456909) (lf 11879456909)) (node (lf 16577257623) (lf 7896125300132025040954) (lf 16577257623) (lf 16577257623)) (node (lf 14564376776) (lf 138003474677808) (lf 14564376776) (lf 14564376776)) (node (lf 141304224522429) (lf 792724800190939174) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 1144039658134208517) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 963882476886474828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1153018271025725452) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391773) (lf 140752253861950) (lf 3391773) (lf 3391773))) (node (node (lf 10847144904496058220550) (lf 113257751363612) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 1135032458745249876) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 846773496901402644) (lf 7315693613) (lf 7315693613)) (lf 3490133))) (node (node (node (lf 1646761) (lf 125353251864604) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 1144008871808598060) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 140747421278228) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 140749300826160) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 113258758144078) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 963872580610719802) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241050) (lf 124809066807384) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153061709118619886) (lf 7969885249331675054128) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 156132597514252) (lf 138547525812344) (lf 156132597514252) (lf 156132597514252)) (node (lf 1026932878649892996) (lf 9371981929517390020684) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 120955675066380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 8560262142076933308496) (lf 3359023) (lf 3359023))) (node (node (lf 11342766245) (lf 1144031961552699420) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 117655798022230) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 1153035863748902932) (lf 7449927759) (lf 7449927759)) (lf 3244383)))) (node (node (node (node (lf 1335435) (lf 3359083) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 8412526040109193527340) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 17248919761) (lf 1153022669743390742) (lf 17248919761) (lf 17248919761))) (node (node (lf 42334217805837) (lf 837768495663366196) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 124807724400708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 140751448309840) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252047977019793414) (lf 139646433132551) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916332548268) (lf 1035930175722487866) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418639) (lf 140752723689542) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 990910677626060856) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 963869282075574300) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 1135020364117311566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 792711606051405838) (lf 893003) (lf 893003)) (lf 3408193))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 7896134299634698403884) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 1135033558257041510) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958515) (lf 990888685379911706) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 1026922978548154426) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 1026919677798645812) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882133) (lf 140752723410980) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 972880884611612708) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 21475344440) (lf 927853679867445324) (lf 21475344440) (lf 21475344440)) (node (lf 1859747) (lf 990869992742436876) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 140751448539216) (lf 3326229) (lf 3326229))) (node (node (lf 125906229436579) (lf 102262634922012) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1026940568519524436) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 1153049057485979662) (lf 2056431) (lf 2056431)) (lf 3440973))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 11142112670088564097038) (lf 8412679162496524402732) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14027448521) (lf 103363623280654) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 140752253567002) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 112159112298572) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675349635222) (lf 8486421110491804434490) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311374549144) (lf 124807187726392) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131228) (lf 1153025969352065062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10404224881745549475850) (lf 126451891093509) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55530505183301) (lf 9298122895628379537484) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391796839) (lf 972880883000999948) (lf 65428391796839) (lf 65428391796839)) (node (lf 3195173) (lf 1153035866970128452) (lf 3195173) (lf 3195173))) (node (node (lf 1035920284480454790) (lf 119852807913500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 1144040757645852756) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 846777894947979284) (lf 1941733) (lf 1941733)) (lf 3424599))) (node (node (node (lf 1812045835) (lf 139646903238684) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 9371972904725949218860) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 103364160151574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564533) (lf 104466222415934) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 1144027563976278094) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957843482) (lf 1035930175722389562) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053766861) (lf 127555966140515) (lf 139103053766861) (lf 139103053766861)) (node (lf 1148555360443678910) (lf 1153035865627951152) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805797007) (lf 1144052852743716988) (lf 10805797007) (lf 10805797007)) (node (lf 98530627489893313900199942) (lf 963883575726997582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 1153002877996924942) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 140751447769168) (lf 3391797) (lf 3391797))) (node (node (lf 11879653541) (lf 1135026961187029020) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 9298185951520720978006) (lf 114912724082829) (lf 114912724082829)) (node (lf 909391) (lf 120956211937300) (lf 909391) (lf 909391)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p33840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e25f4c51117d143fe2808d36a1fb0d6424250fb8ebe1c72390c0590e421f9a87cc71f106a1f2a87bc95912ba01e287ac0d300f143ce7d0833ca1e3054c03c47f18d2a146c23784e70fe220143cb886105fe169c37950ef8a3a2e4a876c245064943ae10882fea1d304dc09f849ea0073e9433c9002a1cf11d41a98396a1af1afc27c84f70b82435a872c2170051438e2ed86ca9fdb1e643d287f28fd33fb43f446f18d6e144437847df907a1f7a870c0df00f1400635c815b2001437e3d28798902f20ac40b50458b6241143ca50dd84d6098a378c32d0de1215e42b878f0ddb1ad4376864505f5436e3fe8528a1b33fc442450d78cba1bfa86ac46f0a1a1392869d05f0b9d434642687fca09714cc82550cf8d2617d437550cd8b8a199427d506186fa158a401c80320c13fa62ee809f1fd1432e10282f2a19321643ce50c788b61102862c3c300f1430e22485790c591d36422874ca1831c8402c4f978d82173410e821f1f2d1e2e3fc878aa17f15bc2cb47198e321daa85ec5e30c5942ee3f586ea904b20942d850b98c061bda85bc5e507ce422a85ac69b0ded41ae360866905160a3483584fc8e231c444255041850a414a3f5c6b710ae216c38c871110921fac820859f0d9542ce0ab909ca16321643f450618d6e13a427385a520c142be36b8eaca15b1ad437850ab8d82087c0b78312a15317ec37850a78d66176c13586cb06824296425884d0f3d4016302901490071acc42b885b0e321c4442487eb20091c5638a8802a147087c0b3905d86664172850c6d71eb1427e25e849ea13b1b041428333061d136e2e1909689af135c03a84daa0fb1b0483e509b817209ca84cc20704e5425e36083351f25425636083350dfd424e360816b1f5d4246351813105c5423e2f28326a11b1a8c17144b7826212c625b865d0961422e30285cea1130fa41f280288d8b1ad43629051210f1ad434985f50dd9159e2998566a10b14ec30483950d3e15da841c3dd20b1420633c8aaca0ff1764367c6790d9d41f60b58f94a0f71c0437c507983fa07dc2ab50778a7614fc0ef481f8e32207c2d850758b62212442c881e8ee71f0c4028772a0e71c543f847a38a3a1ad483986c510921c643f488570f4541ce28e83d70bf61ad431c863d0dd63fac2725071909a1faa837c3ed20d541b604b816d20d70fac01450698432410e36082852085419e1f183df005141963758feb9fd61faa831c81510b9418632186eaa0bf14f429f8028a0bb1b041428314a0b71a5428f86ea8f8320ac3e050598be2405282bc6b50dd9415629c86830bce155a829c6a302620b72828d03710ad413e33484b8a0931ad48244815907a2052826c21304c1412e1be8566a0930834197826b0de640cc13050478b621fbc822c82b1049410e199830c9fbb3f7437950418d6e139431e86c8a07f11ac24e503d88ea1a8c09884b88dd71ad4375503b82a60bca81cc7e9206f2164424477b90561dea81ac6b504260cc413386f320671dec415885e8e4320a43905031851219ac07a82dca05f0d2c1cc456b808e15ac0ef42bd806e07dc0d181cc85670acc32b82bca05b036c0cd40a980660914054502b88ea13da077c0f101de19aa814c27f0619409e13e82dca04b00d40a58078a04714ec2b885cea043068c0e581c90d0e0ada80fc1a303954076024835107ba0e5a80dc047042e077a80cc309034e088280bc3b70772104a80ac6c10432173a809c60907ba173a808c04703f601e2087c0ed021d403e1f085cea01b01241de8078a01700cc07682a5021d402680380ab0be20932803c03301511d7e423875e8f6b21143da46cd8e322124366500589ce13a431e90038b3e1b32800c3010c9613aa7ffc21904a60934189808901ae02aa389c1b30e253ff635d85e70d061b827fdc3c700f13fe67e386cd10921c643c7882d05f616ac3264fc78b36168432682fb106220f43c94fbd81d604523dfc6bf1f8d1c4e1b0867d013e14c42a5880b0e261dbc3df8fbd0b5e0fe27fbc06d09b1209e3e185b10e2a209a7fac46b097a12727f9c16502d200a27d8c4750d7e3ec427e83eb07313fc642c878e9fdf3f342924fed90b21fea7f5c71110b53fa622583cf07ed3e567ca84fc9fcf0e3c0144fe5889614aa7f1c26b06813ef62ee8fbc9fc3071c1274fdf8d6a0cc42fe82130de23f767e182fe9f7314c433f85d71f713f6e09884b29fb309fc15d4fd7897a14922aac5390aa93f563a288350e653f4e351866a9fa31afc1f084fa8f471ad42fd83d70dd6190c27247178e2e1e8a7e7c2850cd53f367cf87fa9f3b1ad47ce4fcb86d600a27e4c6bf08ea3f1e1f384f49f8b1afc7d84fbf8cf6176c3634fb58d820a1418647918d6a3efc38c88491f6a1e44388885b0dde1bc431c85990d8d3ed617e863f1f693f0e42d8fc1909a1e427dfc6b50f1e215c17e86450ddd3ef604f82309f7709dc17d4fb98366152a7dbc44b0a493ed617f85a10d8d3ece35a87e90fd61c64388884910b61b142cc86ea9f630f9c7d7c47509f93eb635a85fd041a1bb4410c5b110b621344104fab8cde17643634fa989861a447d3c67505ce1ab27d2c6b708da13927d1c26b0bfa0cbc19e86ed1f431e747cfc85910ad3e762fe832f0de13e6e04f8d4a9f33027c0bb4f9789f63e5623d847d00513e4e34e86fe9f23144c1e7837d0859) (ReplayFast.packedGroup 6 0x3fe63598ff89fb714e48ad4fc7802a443a7ddc3d320011fc635c87f09f631acc8014f958d7e3e527d1c03720413e4601990088b3b16747e348598d6a3e8a426c69720c1211e2fe9048908b17f481a483d80923ec241dc5f71f2110be299842e906b1ad48ae48338d463f6a416c6b91f7520ae01e9116905314cc88f4825840a441a411c6b5206d207635c90ea90371adc86a48138d66438a404c6bd20f50bfe35c82fe8a8f14c42a34107805a041a2b1c5330ac506de01781b6837300bc0dc41b5805e06d21b2c03106c90d8e018836286cf00c41b340a580560292050c02b0141028e01580a2823b00f408e4121807a048208fc03d023d046e01e811a821700b408540b7807602da0ebc03f03ad04260168108870301041c0438380820e0a1bfc04106fd0e1602083848ddf1ad437745658a6615923b6c84d0ed91d5e42687568fa321343e84805909a2022392c8590e491f6e42c88128f9b21643ed470b90521c2a396c8290e591cd641487348f7320a43e647af90521ee2384c8350e111e9641a87ae8e8b20d43a247858f4a1e123bac7a50ee91d6e3d2875a8e47201439147e1900a1f823ebc8050fad1f0e40287c28eb320143ac480b905620921a4c82b06911fe641e883a8f0320f43c047d3907a1f4a3d9c83d10151e6e3cd87b28feb1e6c40e47bb8f361eea3d6c7f910351d9e3fc87668ec31fe43b04707908e1c1a3d4c8470f591d3e423874e8e0b211438247a7908a1fd23b1c8450ec51936419864c8e4b20b432645b1904616c21a4c7a706911c8e3d4834880b31c9402c471d8e46016238dc71d00b11c3e38d805880171c3c005470b8e16002a386c70d00151c26384800a8e0f1c1c005517786c2175433e83f90136094c0d6854a9fbb0cc42fe86b502b6084c7ee47998f321e948bac8630de542a635a90a885f71ae417d42fd8d720bf2180c6b906011b2e35986ca9f571acc7d546f38d6a1bca274c6b709d113b635b84ec89cb1adc27244e78d6e139a275c6b709d5152629885488a9714c42a547138bba1c4a1a8c04906a145462f29150a24b14ec8924e5188b639428a9c5e322a5439e02490e6a1731af485c50b58d7a42d22b5c1f90ad502a606b80a8a0f314e483c502f809240ba82dc5fb20b53ebe35f8faea0571afc81550298d8240a280fc1f7203d406604a9018821f00d4087500b8296402a0efc04703bd0e6e024839a873f01241cf439980920e621cbc049072d0e76024839c8df71af437d46f98d7a1be237ec6bd0df91bde35e86f68dff1af437f4f938d7a3e4a0e5c037039513e635f84f889ef1afc27b43158d820c5227ec6bf09f913d635f84f489f71afc27d46e38d761b8a057c033015d02ae01980aa835714fc0d543578a7a0d5a08ac0350229044601a8110817b010c05e45778a7615da7dec0351f7902b601980ac816300cc0584113806a044a08bc035022d155e29c85568aeb14ec2ba45738a7615ca0e4c0370391074601b81d0839b00dc0e641cf806e073a1b8c03906e10dbe01c836e86eb00e41ba437380720dca1bbc03906ed0c36360830c861f1b0418743118d820c42189c6c106253efe3598fbe8ab314e42ac455b8a72156a373c6bb0dcd1b9635d86e48dc31aec37046df8d761b7a8b0c6b322c1433635f90cca0ef011c83b47058e0a002a8b9c0930b9d45c602c81070e761c728b7c39b0a7a0d4c335516d8cd603ec8b3516b8b8e087c10e866b22d311dc23c8028a2cf171c2e2809920bd10be2fa856486a310bc1a88398a2cb175c0d9822aa2c70a141999090a2c31adc35a8c24a2bf0124258515d8bf21a4c379515b8a7e171c0e6824ea2a309c48a851598d261a546024edf9b52096476f5157a2ae145c28a8b92a2af2e7c28f8bf8a21f00841f4910ea2ab05440cd4e518c0a0f742214df386c235b66f98e5102e635b28a9c60508b618ca8a8c60508c218ca366c6b30d99453e7cf8806a29b19dc868c2131e5f0cc4797484ba1a2212a797c5fd0f1f1acc79747198e321e3a8a5c6770ba61b1e35986c68ee320ac3b851499d8637b41488f14a28f0f5c7d2514586fa34728a1c6050c5d432619990528eef43243bb51419f420cfa364c6b30d913eee1098fbaa27f374c0b98d50a27b074c1348260a277374c6a881731c6d40de237851b09cd3cbe3638857a06e215a794cf291e5d1f1e41587c69e53151479451398a361baa6a5cd4b02e638ca366c6cd0f1d44de42a8717067944d6251866aa25f06cc897513384ee0a4a898c325057544be33f85310bae09ac10685490456202c41e876ea24309ac890512d8b8618ca895c32304a544a6032806904e5449e01980370c5e170c12751258c0215d2891cff10f3944861068260901b20ac406511f8bea158a38fc8350e3e016288ec45721f343e402c50fb80b243ec0da511b901620f44275119828a01e23f1c7e30e8321143a05107829e441a417c84d105e193239dc8470e75445e071811ca22b4454286850f0a222e5288ad115174214645fd51158a3614745c74b97972e147c5f34b9b97e2144c5cd51138a2a145c5c651119866304c28d8bf8a21f0e6c223510d808a011c1714831907a20c4326477f909a1dfa397c8450e5d43be88690ef17dd443628d851f17311ca64238728a21704c416f510982a2441e06d8078a20b0ca416d5103808a011c16f510181ba)) (q (ReplayFast.packedGroup 6 0x4ade29c92b5256e2f8c25e8cf6a56f130c65252b5986215ec61452b387ba116c30280cd0885158e22d83dd0c0a158c2214ff980de01b417945cb8da21c0a2b1c5e308b60f742ae836d0922408420b808b0b8e172c34b804906f24a4c302832905ca03340c68339253e18c42bc8209077a4034831839b004e0d4c16382bf06660bc47ca92990cd619b49568563188a2cdc7fc8acea55b11bc2358bc6a53f081494f436d86720db23bbc77706790db6194837908b618142f1836d0c6215e483183dd0aba0ef41048597088614e4024929305ca0b1c15f87030d761a0c94c85cf0cd602448b48217030e02e4806902505e24abc2b192ad2565158e34785630d554ace54492b184d639d2957d2af159e1a045f152ada0c61b5c956868f0ac61aac957c6730cea2aba956ca89159e2f8c50b92ab84d604146eb4563907e205c2fc8562a5531a3c35591a30d914a9e8b484b2a37b19ec8de50638d26421c8318828a54719a4259436d88b60f74302836d25430344221436d86720db2810c3b720414a76102804907ba4a4c1c7838900f2051425986550cd2199494e92a117d30dcc20b44538ff221721b6c7030d760b0c10286270092116c2f183dd2526181415f82c525460bc43428079076e405c20b84ff0dae013c2e7823704e5013e0cd85e308b60f74949804900f20edc20b838906da0e8414783ef0a7e4a9415d8111003a0384803822319e6107c0278be9023a1d243a387610f72114c0288c95192631f60ce81b497d331f46408c89190e15145f4404f809e114c3e58745024231ea952c24103954a8e15f82c70e061aec2ae82050c4e116c2f183dd25261814179807525320e3c94d929d06e6105c94892a18b9e110c94fc237252d4a7602485390aae173c33581a5088602448b4529b8da21a0c1b98412a5331aec024916f20421b442094be998022fa45f9529781a209ca94ac6770d894a4e01c8033082d4a4629e86650736110c0c784b2a51f42b47e6852aa51b05ec3ad87d8a5171b041428fd2a513053408b52878cae0c4a942d0510d954a0e1e79034a5034144364527f897a041493ec46b091149ee06a80b0a4f318240ee8576a4ef1cec3a1476d8eda1e7a93ac105052949ce38a8528a4e319bc364526f8cf2465a936c285066a0c3a935c5d5246949a613b82fca4cf0f4c1fc5265820a1232269d0c109a5498e85887548fcf1a3437744d38fce134a930c7ff0a51497e8b5830ca4bb1764365525b8c861694272525990c2214c85686ef0b3218e436346f98d3a0cd437c52578b860c5292ac5ef0dc1494e07e82e5056d4946304869f072a15ca927c1b30cfe1522926c46d0d1a4722925c6450de549262fe90aca48f19e436452458d0a1b82921c2e505b949063478830a47f0a1c0ef523d8b421b1a91dc6870cd548e61ac8416a46f11b4273523586c2152a919c1c7057548c613f916b205148be7f584e8a45b42242e7519b8d0e466a915c6c720a21bba914d16b0625489e34f866aa3bf18248ef52258d0e1552911c5a909c9488604380288fe3056c3f8521f8cf61b1a90ec4bf093d486e0e38556a43309fc18750358bfe40d290bc21f0621485633d86c8a4271c94424521180ee01cc270520f83a615da84fc46b213d434e2e6825082df035420b416d82de05b418490d2a41b40e4274520b8e2a2102904c27f056d481e39d871aa40b071c2f5855aa40719e48c19039200148062cf86c6a3ff0c6437351fd84ee0c028fdc7f90f2547e625d82e50d5947de2358484a3eb1a5425e86ef23e73f3429451f184320c328f7c679097a1b244258528a1f343e422951ed8d1a19bc7d951eb8cee1b1a8f4c2192051479e0459006a3cb06ec12651e388da47228f0c8530eb205da8efc3950879477633c8695097a476e8e78528a3b30d3c1b751d78d32181c37b4fb39f6613942cf85a523ab1b1c82886eaa3a71a0441851c98cf23ec47d984e510b647228e8c4c30a51473e3fe87fb0e223e7c8e6c6c70b321baa8e5cf9f09ca47262d286ea8fab0d842ea867d08d612143ea87cf101a1f342a3849d238f15e41bc8572a38b41cc27351c38af2470625d86a8a37f414436351bd820a123436391bb8fae214a8dcc34b072d46de2ea84bd0cfa11ac8dac361090a0fd43e087d4a36719c423784bf21d546c62418e02a35f04146f551ada0e213921b1c3630f3601628d5c5e70d061b7a8d4c6710a8d3d7e22583611ebd1f6e3ed883686db17a41b68554a34f0b9415a51a58bce4632875c36121d5468e3888838a343054c270519f8ce215ec35550db897a3ec486d4ff984ee3fe28bed17d09d146762bd90618baa4182875d0eb2001466e0e382b4a333216c8389000a32f176c3634fb1a0e21c447d8519586c212f4235867d0909464e3838730a32304748c7c7410e1d46363418554a3170f4c40d47e98fd214a28c4c547230f12148c2c7d7101d460e2ec86c6a30317b427f86dea2ff40e4364483b889620ea8bdc21322f545f681c86c6a2f71b1c8bcd0d905fd45762f686e0a2b7130c7c2511f8996149288bcfc11059443e1e984e4a20f0f5c27250eb890a438e3e987eca1ab19cc26586a8a0f711d427a506186c2151a824c4c30d5140de30586f68f8b1f143ef849ca06b0834405443f8b8210fa810c34b073540262bd86a8a00712fc354500187a63e927ffc6c11ffd) (ReplayFast.packedGroup 6 0x1b829a0c69d267f180c19c8808a67b07fc139533b82d6427299cc0df04e54cde82b85a705f512063c087f910620a5424086aca66b0b9c899533381f211fa17cc5ab05f220ba998c2e70d554cbe2c686010c5942d630190b4a65b1a9c242532b903e1daa229c45320ad4ca68ec836f069612ba993c80d0fdd4c962a383f526471f0c407532187860dda98fc32d17d54c7683988530d954c6e891833ca6331af434e92caa62f084417d53158c0e4c4e19c8f92a34f217c42e880d0ff2152435581ad234d4c4632f82b4a61f09fc7ec82b5029604422e5c5cb10b920164028838a61b3e7c82b530b9f9a1baa90dc5eb24354c2613e9052a4631b0491841238046007409192a68e6f1eec39b53078c361c3a982c4832607038c085441d8b66170420b4415883a16e420a44118822100c2e753018516087418952ff8292044297ec5eb0aad186e3a0811a8c1f186c30785ce82270a9408952fb8d0e156a222c7bb0e9510fe21f8444a5f3181c37f52f780ee01cc26c52f5829e066a979c69d21714bc61de839ca5df054497392ed80e2066a975d2eb0996130c52552eb94aa12f453052e9893638aa973c15109bd4b967f892e38f3a0cfa970c0eb02214b7e06a9154a09f1a8c098904f21214b762f786850dcd102e1ff840b0b9d0b86170865f05b14b6e24c811ca5ab10d405e52d381ee19aa966c0e302114b2e13e866aa57b153c0e652bb886a0e72955c0ed02214a762a88372a5331a8c25951bd81ca05cc08451af811202aa862c1b903ae1d8c3ae473180fa02dc05187290e613f76083927702393756144802888ab1154399475181ce058408e87450ea11bb67cf8ff10dd9350e3cf879d1f823e7c3764c1b8cce196c16f4beb8d722fa4405879510be1bb25f4c6410c922f6e82b8acb9f860bea541c3e709f929c68b492a7095e04b47f34a5383fe0732501c201039515b601c90c486db15441bb404f809e1aec95d404f88b618142f182c507ba10f40248443009e4a4c2e780910ada0b1c1b684190826033481091af254d0db61b684ff25750db6302845b07ba178c02785cf087a4a7431883bd0ada0ccc163820b0af20db419482e514060ce415f92991836294c538846b08da2faa538ca71162a2cc459991ed161529c65f48c43180a30748ac8fdd1421294e5ee8be915fd280e302845b0bc60f7421e8443253a18c410483bd009e173c2b685970666024410582c50af201241b6929306520b9495384b3034a085c32a84690ab60d6420692bd06720bcc0a5814f15061b5c5658a0314a6350c5384a0394064b245ef4a039baa2f6c6a18a029bab2b046a1c4cb1d052f6e0828dd71baa089c6a14acb95022b2c5ed92ab141d2a0e5418c3f15022b2c5ed8a0f0bb646f2541ca8317d228c49648b329507310c54192c98d1a216295ec60508b6178c1ee843d08864a74318820925260bc405c900c97d319bc95e86c88b971fe4355456d8c0a116c1ee84430bc6013c2e78091087a4a7431883bd041215e4024837925260e541c8856d0b1a2fa4066900d204a06341b9841325920ccc2e551ed8a3647b2964cf95235f085c80345cb86520b948d792cb259a1ba496486950b961bbc15f885d0cd61f7c3fc8469093a4b4c2618bc90ce61aaa969cc27097a2f52966d2cb25a618ec96652d3a5a60ce461d52d3a5960ca417286910d5620e47e0833905e22b244168b2ca5972ff4965833918014b2e19482e525b619cc33a82f1154d46be0a7809b06520b9496586e90e061b5c17892d525a64b6c5f68bf7176e27cc55a8511235d4b6e34686ab25b320dc96bcf9f259d4b4e96992d58cfa19fc3388aaca5a71a5496a92d3259e217442d87f91f821aac590882d15854b5634a92d510ba216c3fc87570d5627945e18b0102b605da96ac695259f17f482b52cb8a624b2c966d2cd259d4b4634884c30a1a1272967c14f05ca1c0c36b82f1255a4abc96892cf18622f8c969c4bd1d054b3e35c86910d5620e44178277259e2b1a968cb25166e4b3e2618e82a5974b2c9668c0aa597063496592cd8e021412965c70317f62fc458886d7177627dc265815b1c8d4b2628a851b181d4b1e39288368edb1db419e52bd909e21243fc8ff10d564a7e32282faa53b181422d83dd0886013c2f18627257a173c94f84170c0a116c1ee844301a210f42f182c7258a4a7481052bd8d764af2962c2c705864492961c14b05420bca960c083016d11563a2811a88a311440298454a57f1a842bb404f87ba116c302853b0a72013c1048597077a10f2027c65b0cca171c29d853f06da116c2f183dd2526181431882051ca2010c94b80bb031a063c21e92a709fa408419c8417048a410c0278c1b983631046018a0f165e4a4634a8fdd8a363f72027c45b0a7618142f1863105860db47288187031e0f7421e9293008614fc32d80bb254e40849488ca5040a4a5c20b824501a20ce403a818d05e60f7433284fd08b61814027843ca56f174c959c5fd04261e3a027c45b0c0a178c31886670a76194c02784bf09862f2a2c5c19d03ad0db622d83dd0c0a0db421e45638e3a1eb42c5436d8bc6116c1ee855d06da124481084170c0a4acc2b192b725754af635e8702a5770ce438152b78bc61574248902108260ca417286bb0e021b5c2e7853d073601d41de819b0c6209a468092b721e6421a95cc21305fd))) (q (q (ReplayFast.packedGroup 6 0x38408d546189220472a2fc44507055176012929ca8b7054421b54598aa2165aa22c1732889515e1e1837286a707241a981cca8ab1034055545382a651461e484dca89f186c39c544d81aa02aaa25c0d5200d48ee13e923aa8930d2c1db836ea88f101c233544580fe028aa21c20900f10b5603e80c1016d0b3e16782d50cd5510604380cd015550fe24d837e857f0b1c15f866aa01b080c806543d81123e42a06c0ed281950ee007801700f150e6006801500f10a9e077811085370a9c14d866aa86f01b403884e0a86b3fe48aa5433869a0dc21b1c041068a0d8aa18c2090b2d50be3048574a85b022c04685cea85715441b85429884e02da94ec3c325394e2e0fb938aa84f108c05b542580de01dc056802106dd508e03e83f3014950860669006886f00cc06a8078886310c421b85cea83f0cac416541d8cde1b1aa0dc32d04221bb296ec31d25b910ee1a78374887310e421d85cea83303941488106a82f089c052541580da01d42f18466a827153c15e54118ece075aa07c6d70e0550360a681109fef01c47fb540b83c606740dc54098bc6106aa03c09101793fee06f8ffaa80b007c05e540380620eb486042a985524e42a00c24d04a6035c05553ff8b8e14e429f93f5015601bc06b81cd04994ff6047905ea7f7199454153f58b8e4fd29fcc5030dcd4fde7cf86eea7eb094c5298250a7e74b8463d53f1826a038c08d53ef8cb6199c0c3818305c54fb601b803304a54fae03f80a094a714e429f8a52a7d3053427053e782220ada976c07525d94b860a092e0a7cb036c9eec14903353f6e9f293dd1fb614ec29f826f04e2077c64e819b0286306a9f2c5ef1fb6171c12893e5193a052406a819aa7cb17bc2e38fdb049a4f7432986670a7214fc15b81cd00de01cc0cd8c9ca7c7102405553dd8bde171c7ed93dd19394f86018802f197143ee0ce90faa7bf052c95553dd829e066c06d80d504a14f6e2068374a7b3021c05e53d7994a32ac2918ca2a7ab054c9e9c3bb09c14f463a3811ca79b01d49e653cf83f6077a9e6c07705e54f2e4f28bc302b62c029e4c18102fa0b729e3c149022d4f165a78b4d0af62d2a9e1c11d0fc613429e0c0ed02294efe21090f8a77b0efc9cd53bb8a7214ec104859700ea0bca9dcc5390a7e45129dbcff10ef9172e17385cb210d4ed600e80aaa7670af460d53b1828a4ebe32d86650965338e69386a719c54eb669d93ab9a5e1a9c67353a98172110a9d3c6d7194d4e9618085af09d54e8e29c853f040607328c4c5d506c246229d0cd17090634ba9cfc50d273b11bc273539b8a7214f41b953998f5a1c72433c86510ce01e29cbc19b195d448e20283bf06e13f6e2f7831d22461b5c7ed8caea2470c742f78fdb194d440e32d8667220540c601a90309fb7448c9c98fdb272b066c03981432437196c333853b0a7e486a9c9c06500ce066a9c8c14b022d4e3e29c853d07820dca891d123029e01940cd538d81b2119a90dc1df05bd36a60b4816520bd250e32d85bd0b8a199429d8045008601244a184b9088e249c6d488f6a28b08040e64d1d8cfe15141494b978dd244545cb4c879a3a34a424c8c86a2473f6c97a50bf83f2077a818c0ed0112417a7edc06f01b603547ed4dbf80de066a6dbc7f321be0bf26d5c3d709d136a628f91449b471a0c3734d93a2460d026c2c687243535fe28d8511161131ae583851516251c861de8da8856300f41588d848aa71c8426843538bd61552158c03f1b2e01046d783530592368c2a9868718d636dc6bf83bd076e36fc1588daa9aff1a1c01f8d97008236bc4578dab1b5236fc158c6a712aa245c6c98483056235fa2a9c0411b5e154c6358db68aa73ef46bf803f1b2e0b246d18353008236bc81884831b560edc2a95031807e365c45282911b260af42a78dbf0d4e245a2a9cfbd1afe0d4c0208daf069622bc2a685531b7d36a60fe90be92ab1a9c2a28954915f0d2c1b9455386a600fc6cb82c91b461a9c48b88af09060a446d58d930aa60dca1a9c0411b5e0d4c635c147095231a61dd84dc895b0f9c22143539b6e00fc6cb80411b5e01146358c6905a60b5c16882c91b5240c433584ab1b460d4c23f86fb095a45bc1cf83b912f70f9c3028442895b00fc6cb80411b5e15bc6df86a7065e25ea255c4ab095a19aa9c5c1a303914e2606b9006a5a311bc9685387850a1a8416e430d8516087418653858ab6080c2aa4eeb829a043a760cd631d82089c775538381ae037c20b416f81ba05ba9c0c5e308ca035420c537f89961a34985d30b0a514df631186170b9d4dee022804303314dde0b5906b26ed4de69ba8312a6ef05ac9ba8314a0d719a483553758b9a087410f8f94a6e7036c8aa537188de13b29b7c603212d4c961b09324a6db08240a782f2a39311b428e91c8a6d70ca49a9536987ba116c8ef53678e0242d299cc1f926714d961998f2aa6c71cd43a953618bc24d7e18c92448c6f20dc35646358c6e16cc31a484d8a6621329aec7010df14d6e8389106a6b31b1c81c91068c17182c7c953578c164252835c4fd07da41aa8dfd1bf20ad4d561ca869f095d44e634a9138a6a7424c0b585cd06294d4619a92f8a36305ac18750138a76404a7b4cf6923623e127e7c6c11f9d4d3e86f886320ad4d361f08faea6971bb49a4c8490d914d1e0b58a82a68b0f9c21e53438e02) (ReplayFast.packedGroup 6 0x544e2e084fc9e3f4b8415c4f199e3e378c2418f18aa2311b4275550f808a010c0cb550d80da02f21aac35508fd542e0958028aa130a1418a85cd043a087c27d95010cba11f423d8039221a00a2a83d07903bd3ed67da85c31f255416012946eaa07167c2754fcb837e3f2aa80c55b270a0722a7fc68d0d2a2edaa7ec5e30c0a0f74728843d284222bc20b54fb87ba178c7289421083146b689c846f0a3646b442d54f9811202baa7bc27f29ee03b47ec8a03056d53de13f930f039601cc10093e6a27b1804318913d22494c463279310a3cb085c8f2537982d64de2a7ac3e10bc605b2a79c2690c6941be2e986770a910a0e334828320de13f2a78c4f709f211f41f68028835707740d554ef88f60fac27a54ed87c24162906c3d3241a452aa75c1bb035553a62f088090c9e1b82a73c1b327fe4ede9db9334a9cb09ac1069164a9a321242d394d0a9c711d441954e184323ed2802c5e507ce40128bec3d322f9537e2ea85d7146d537600f82172801536e90f90d910594ffe13b9316a5371c2c3a98160a4531b04914525f8d82497a0b6c6c102d9208635a882086c70e8c1b1461b826e186a8fbc5ed253547d628a91f4a2d71b048b5516f809245ba6bfc67923ed31ae6bf8c6a8b5b16d49ff412380ce048a17cc5ad05f12fa62d18be8a1b7143486d50eb8cfa43aa7d1c1f71f4552e609c94b8a2030114880548d89fe5232a0cc13b2831509e0629426a82f031ca0b5429818a50a291dc53924754b6e09c92daa8470314a11473181821cc2982c1392609467e347919e869314d41a447238a6a1c8aa2cc20328b152c610194b088670ef4219548b8632522a95ec203257951fe1f1947ea8570f0ca154c7d83c631f29fac5b527e9044e0a58112909b17dc426532f8bbe4cba93cc6a124f14a960ff92a4885f1a4c217482b826a20aa414c693105120263018808a843021ca10540782924aaa9ecc0d1280d0ac601d82b0915f0edc45752f9819a4f62305c3390c151a6634c92f8a40b1a1c90251b9876e46e21a8c3b906a140be1db902ea03f00dc80f48218a662084843549b8506526aa6cc31b2085535e3cb94d5a0e613aa99ac67526694c6e195931b283d534e86f88550d9153467f882fa84ab0954a67cbd126bb180c989534f82b613a2922c31d24894d2e97082de85b3180c9ae425593c20b642cc85a1269e2bec12a94cf0c8a09dc41a8aab177a4d2c5e784ff25b94d2e19685a10b32533c31f934aa99f0cb4a674255a69e2bec1968255155609dca67d4c90d1a2f327fed4490ae509565a485d9179e17545e48683269e2bec19682d90ba24b7418e8d85038e48147fe858d0b26189c12a836f179609340459455004a1a4c03694c9022209d415d534f85b24d3c5a485d90df22f3a9a7d34f17994a069409056a69f1b0416c8219269e2f3c2e98bc90a72525c5c185990cde1a3494094cea69f0b6437cc31b20d10b662cc85a1149e176c2ee85d7179e2d245e486830df21c045e68bd10d1a2784135832f10b2415c17282e710be2aac3bd827d04c2074c9a78afb06660c6416c92e1056d4d3e2cc905710b63f042d0883505fe2ef40ab92a187c246ae27f84f8906b0cb40ad934f05fd1be641a8bd10c06293c2ee8b490bae2f242ed8bcf0d0646045de8ffd23561be457d51ab93c2293c2eb8bc90a72176c5e786bb0b3e168417a815b06560c7c17f879720e613ac234869d247520d62e88a4f0bba2d242eb8bc90bb62f3c34191ab29a62f2c4f09181177a534457d92a1106a2e0aa69c58d265e10142aa4835865e176c5e785dd1692175c5e4868323022ef428e859f0d2620d4423885b03a641c4272846f22c62eca950ca4f0bba2d242eb8bc90ba218148a9845b07ba18b42ca92a104e553462cf85990b420cb40ad82ff0f2a1e5c3bd907309d214745c18e5122a602cc1348262a99f1bac82d851d17662ef41f09092a99b3fb418054cb9fd61bcaa64c5990b422f6aa63c4090c6553161e484e0a9870cbc2fe94c184261bb4424905710b63f0417d863f0d9143c610290f08553052c154546f86de51bc1b954bf8762032c38754bd81b202c2a5dc3c509b951661e1945885530aa415354b98932039c08e5225839248940e554b783d21514a5ac19d036d45ce06880bd280e45caa59c5b908850db61e1836ca96315440e654af8bca18c2a56c0d7290152ae2e185cd088d52a606e819aa94f072c013929ca94b0d341b754a381ba4552a50c4072891527e06980bc8f0f03643c34ffb840e3feaa4ec097012a173a219c56908660e62a4dc281005152660698466a92f18141ee85e30b9d525613b941f276e0a52a49c5d907a60fd2880c143220152461e783f4a91f0ee41cc548d87c217b427a86550dcd368e2f38da2a91740a434294898b761b9aa43c863215952160a48111255603c427d548381aa52060449006a8ff029ca3ec21b013151ee3008572a8f3180431854779f3e416aa3ac18109f150fe1d58345084250fa966c135259910fe21f9021289240743048442a8e70dbca24834d087951c62ef85568f0f101c056461b85da186c3c3542f872e50bc1cd52d381f24b4a6dfc0731b7d51be2f48556a8db102c055546b80620eac8605469878a01e2a33c3bb00f1509e0419426a5ab034c96a53e381b24f8aa27d44f020d51960a884e08497092c2dd8254a8c7)) (q (ReplayFast.packedGroup 6 0x20ac3a387b91f16457c22854fba6ba1c0c28280a5026238bc69b8d3511ea178c13e86a3092219ccb1f833320a647a417882ef0552380441587470f723e2c8af94fb2c7158fe5918b252c7b1a34940c5fd065e4a02b1dcb13164a4934b1bc51d15d958d67a18f39090637b296bc5db237d49365898b23249a2c928b9c68d065a3b8636482c3a5ae2122052c28f26ba1c0c351849102623b842e485c50a0a38bcb1a822305864d7438185052c6a088c0988e2f07c60f742e285c10b92178c24883ef1e4a0bac7c5811f0e861d1c39487b908a211941ff80bd1af236ec03e80c1014911463198f7d22e61142770c131051e4d7438186a30922141469a8d371c5e58d4111963705870aa4700882b0e921d847a3829f1da631f477082c306563d5ab1bd35d0e061414b1a81311c5e34dc69a88f50bc609f4351849105be3c94175811f0e8e1ee47c596370c021814b1c846308ca58c48aa8eaaac730fbc20c8f7d25f2114622884271b7558de02385e30d46173c10d821722d212e491d88af0e42106c11b862eac6b0bd41928f46ac670f042705631896612c423b8398a2bf118c23284e122be01e2ab9d2f9032147260fc8272929314cc1eb9572825304a4a6248f58bc600e40199613129a252449b88f50d1a47226f0c4bf1bc158be41c8e44ac5b12fc7a1562b84d63c12b14c1052c4f3c949c88e008df70cd437d56258d0a4602b11c46306e55886852833eabaf116caeb561f8472403ab0ec46b097e1e12b0dc45b29f556deadb882eac331634318559d961256745495617897e3caab0ac5e308b65522b09c45b07ba105ab06c1192c191e1633982e7020a0a5624487d90fae1e144208294ac23056cafe560f8dae3c029d2c15b08da19cc13b93a52b05538618d94e0ac1b0b94813560b8a1e1fa4afa560990861c5c19f544f81c604d4a275607856a0aa415d555fa93a557ab02c4d71e9d0a5614a86acac07056cab096018fe61d6c7cc55ffa86e4552afec7e9246d546ea8d8342abf709ac98d55f9873212c2413c82729214b9619582e725ca507aafbc039006e156aa8cd5192a9557d62879146a1fb19cc3e987f90d621ab42bc864321fa1552875c46d21d546869e691a0aaab11acaaa55f3a48e21247f895f182ae4ae290ec46b243957be0d1824eabdb0f8420c55eb94ca57245b055e9843256b2931c5db232e09ac106926310a1579e36488491fe24ae2af2c5330bee0f5c40555e3825e11e407d532da0c20d8499655e183a64492920c5332481577e25f90032b5756ac24255dd8d46442aaedc57b16ed57663e986790d6614c4830836110621a9424255d787ba18142f184bf1c8a400c242848905ca15e41ac80fd295e105c1228241056557563318665292d574e32d8285066641740b3910d02c6417aae8c6a322d5573ea108440ab9b194c29c94f6ab9756a4a9655c9841a5722aaec849216254b4236884f0fa621443e0955cab9309acaa2555daaba499aae3c09f1ac20c146b355c58b8a19aaae1c33326ed57060b59536ab7f4174aded09d04320c9a126c26904990a0e1408282ab7711b40ad84eaab7318242b955b78b56192417d55b5a78e37a2188c315062209fc19355b38bd2105aad8c1731a9d56be08288b2ab5b05ac82e55ab8af20d642aa55a982ae4172ad3c5ff101556960ad9550aad73fc4858846d02b655aaad1c1571039568602380490aed567e03b81de8e9f1d0c3a7815eab3b0b9c722559b87a60fdaaccc3610919565e0ab9550ab2b068c0ef559382d6136aac8c33523d117ae2f585588f9300b4018848c8f4f14843d387c889b70a1426d4fb5866a3ed2ac7c0ef022956361f384f8a30b46142a5558b856e562607e8488ab0f1fcc86f92b986564ae20aac12502a956162418ea0909b2134621558385ce49d2ac0c131032155fe3858746a6474c8c933557d813e3582abdc32b042655daabcc4bb10654b1e9638e44aaef056cab08fed05fd55d623a866aaae717dc40f5501804e0daca8050038ce6400aab8c4bb29c555be355868f180d55b68388fc12ad713acab4c5af05fd39163398e44a74b4e943be527584ee49d2ab3c08902e1559617f956382ae13e29d2d0b11fe24e92ab0c15b2a59400e3489002852b191414a555fa5a605c2931c771045d0b1e16382a882f354b49318178a99b5334a96555d82e61232aadc1d305ca0b6aaacc7610e19555e2bc8d84a9d70a04a755555897e1222aa9c20b101512063398480aaa311b41eb84eaa08f0f4c82354eb842e53aaaa7c0370066092aaa5d2fb2a96155a90ec691243955369028d852a970f0c1b7554987ba1062919c6872465403e2f1900eaa8f1a7c8925545813e1774117554386660c3aaa0c07300da09caa9fc33323d1411e823952caa7b1774405553b840a09caa9cc1fb05e554de10c827f062e0c4a8f4c31723d154d61eb84eca0d74dd48358312aa671a1c7e55531a5c2065aa97c65d09f9136e19a84db0629103e6ed8e3f02e63552200c401081e173aa91c67d06c2548ca96c46d2a4d54ae10c905caa5320343e09176aa4f0f4c2755525a85a02aaa00d4010112094aa91d3270a95548606b80b0aa3f16cc2e08412aa3b0d341ba551b8e2e210aa44d48906253f2e2f485551f96155aa8cc1bf0051545e1e685ce9c8b1a4425f86ac9bc7378c72281731ab5545602483930051) (q (ReplayFast.packedGroup 6 0x3d0436b8f8090e7376c43984bf08d613e4346827d014a34c44dc8fcf09fe4b7451685fd041a09ac42c905705ca217c42e877b0fbe1fe41309003256a147cb0d8aeca56b074c24f849d0232158416f86a1163d3f3e34284bf08d61a343398b1318d61bbc42f885d10b61dc43e987f920e21224722882309ca03f40b982e50b5e167c15b82b9063a06b41188a2c9a63376c27c868d1a623f3a926c85b1f825592920c98d042617f48a0c26b2023350c1a04fcf9bb61a1443984bf08d613e413e86731f9e1fc410985fd0dda350c3e788371c8a0b941a0826b2022299a7e7c685097e11ac34686730bfa415c42e87d30ff239141728fcf20230c74ac54fcf8bfa415c43187171fc626326edc4f9065e376a6f8cc6b2499376e9ae86732c7e029426b8873097e4d743818f43064a13e4346893709f211ac34686731bb620e441b82f91bcb17f43764ddb814a135c27c84bf26ba1c0c2358673042617f437687cf1092575c36491571f09376642d905697d314147c1487389f21a340528b09065a2fa44f688731a630f8427f85fd20ae216c7e09563257121ce196868d014a21cc5f34be98ce6029427c832d05861b245fc42c38d1a0b0a27cc0a509ae4d745fd84bf09f20ccc8f48a7717d20ccc8f48a77129a25442f6868526be0c64821909d061a087c0b194f704d63f2c3138ee697d3282419984bf08d619cc3818c331ea61b242ed8f8310a2213c28287710fa61fe4ad6816b091239141058e5b02e60cec11744f9a6ba2c9419580a509ae4d745fd8be90bda28245928d31182a13fc96e8a7704d6376427c90029bb3210c38b834089f34d7405284d717f62fa45048b250bda34c460a84ff0d0a15e41f0894d12a213d427c94ef0cba11f40b480291f964ad461681dd224934c634284bf08d609f4339815b2ada55ac41c87cf1c8a400c244848505ca15e407e8359056e0ae42aa831d203e4ad46168d2f8d4244925f4d35d097e11ac339870318663d0c6978d310d920c947c1884f0a0a1f4c3fc848520060d649028c29256a15146168ecd0c02587a5d0c45b2b9e58524a7c1f703bd252e55988bb161107565fc919714b902969ae8673014a0f840ea909320f613fc4a5832d2c7d252e05283e120f613fc7d7815721260754346935d0ce658fc49bc93710b64b3a49bcfc1257122f629c86831f9d0a664dc88bb134507569ae80a507c219cc8498faf20f62c940ab84ff2bce30ca052c1d5050a029414c868d126e0ccc82982e527220cbc19994e1129622f449c494b90b2287249cc85913191db6173876c926f075405285ed0d0a0c6414286a322c60ccc821909d008e47a4186916b2bee53da14cc1d5014a4d7414c8ac71412041449b832929c229dc142916320a607ec7fc939104e609ac6ee8dd70dae376a49bc29914122b1c08282850666414ca708ff9272229dca9d826b1bb11db6a72826b0ed90a664a68951050a1a8c342831922d6410a0eac1d5014a17b433990110d1a24dc5898a9308da0b9c19785fd20ae21743e987810ff21aac2bc89b9020a0a6424681ad06b215142ac8b1c926f1a3445d8abb042617f441a89a2917b04146f88de50dae37ba45dc32d0d1a1ad417382770b56120443ac79310e919362d5864d1062437c43ac85d266d16ae2d58be883ab4d742ce935d014a04c433981d516262c94236868d0bfa415c42f885d10b61dec40b87f920e221d445e88bb02ae0634aa88e5115d922f634682e50d5615e49628b1f0af62c746c28859145922ee2fe868d04fa1a8c16f81d3117614ec29c8b1f163a15ec2b248bb8bfa1a1435d866b1176082c2d794972c6e139245dc1d3117622f4342826104ce09ac0598a2d28fe0c748b481a3056921d613e905305ca14862fe83dba282415a0eac13103aa1a3429083db10e711b40ad956d10b6415c2d385a529ae0bfa1edc68d014a084c2fe90571a86217c42d877b1f824ae40ab87f7126e24e4342827d0d761a8c16f81d304c2099c13580b307b6299a290c0a503aa1a342fe905710be216c431877b1f821c5c95c821302ae14843fbc2e5067d148643a88730d0a09f435d86a305be074c130826704d602cc4c683dba8fe0c747ed82b50cd606ec8b441d58d7212449ae8673129e252c60a8a0908da084c0ad82ff2ada1e4c3cb877920e6569491b84eb174214842d283d907b639443fb9369016630b413381d5248209ec38447db8af6467c3ed842ea3bf1b5c7195011a6ba2c9460a88f5958e4e94504459d86560cbc592454da6b6216a052c0a526ba1c0c35188f50262167414291630666414c02381fb1ff24f34808814f20ee477c22d860507ba41642a651df86662b060cb8193011e02f2344c5051ead16769ae86730d120f742ce46898bc64d74381868908b618148a9862d23be09a421e857906f22b045928b1f065e418a560c32b1582445e173931a95832b1c8318ac08d134d74339859dac760cac2ce91170d12534ea69882c8b3b19cc6098ac518662e7c23683d704ee1a342fd82130b3a2faa88bd4fb0d1a1bbc8f1885b222e2aeaa7dcc1517422b1c8a38fed10591a2655d8ac70a3a2a8a2a6c6c10bc6173c316863322d6081c13986890a9a4e0a8afc50508a30cbc7ab40a5a6ba029413e870309220fbc2f188f50a0a34d469b81311c5e53ec2e685c107ba58ec199904320a60a8417882ef1c02) (ReplayFast.packedGroup 6 0x2874342827d274a297423584bf042617f437687cf106e122492986aca74b28ec35f84750d464d6c91d853d1bb629ba9adc6bf08ea1a8c83253299dc20a628bbc037006a0aea83cc5fb079e2faa832c685259506f614c86e90e0602940de4ffd88ea1a8c098903d09660eec792c4e102a23a2a6ecc3611e650a6614c8f251bb20ca479ac69d10113c9614c8179014a4d045b78b2514ee3c945638a09013e37c426b8bfb097e357ca90826b1dcd37c635f84750d4637c2792c67327fe1e4c3c09583141137c65b7868504fa48ec3358c290a7a376e1b0837519d937661958b2485334d740bc8a770e060a6413584750d4604c481e8eed096655049e94d2d86721e12589c2e506c219cc3d987d3246a41840d686a7056603f424747858c061bfa14cc4d72c5a2fea0dec50b1e8d05e60de81790432536414c44518a064b720bcc78502f21a34696845102ae54b48398861111f0cbc967445182f21e1469683d3014a06f414c8b130a060a1422889390666417410f80af065e17f47ab8d67235a1b4c04f937b111e574452e4d2d814a11442d58178962705e40de80a50666140c1978f2c8b571a3451d85ab153920862fa882095db4664377478582f21a3453384510b562aea228c299037a02941edc31927490a660bc80a50a0206f43748703066611420bcc299037a0f6c9ae8951129a30542368aed06320c6c5048ac714ee027c08287130f0a05e461484bf02ae0a143418bfb2ba24172576c29926ba0f6c0de80a50ce614043818c332306214442787710ff22bb456382e71e4a39149e691a117f63e0c35193291ece120cb134aed862e29dcae48a08940f12fc6b949cb8f7a0fe247ac6011ff90f6e1ed88f51a5a02942818ac705ce029479a48f5a6b634b21edd3f71a590be62f086e6853302949ae8b6e837b23d419781bd11ea0a642fe8a9305ce1a341ed429985f20a640de88f50bfa029456d831d145a26e43469057096f217c3b895c885f323d419781bd05f228b414c80a5162623d44e58a931bb60b9c2fe85ef15b60f4c34686b50ce6415c42f885d140e1fe458e86ab0d5a1a0c2bc84bb0aaa512425b49cb8bde029434686850dc217f456d83d30d6a415c4e5885f0a3a2bb43028a07163a0da6aa692051b0a0da43129472940f1f0440685310baa554c8bb49cba0ca400217cc1bd11ea1a3417c894b952616ae173885885f34fdc14cc1bd014a2b6c47a86e90ce62c8cb1d8df10bb21b1c428880d065e1b1458f92510af216348308b1c837b23d4346832d1176281c4e581bd157611b42d58298837b06f447a8a0713960cb4346831d05f2299c4c6846d0b57056cabb956d0b4e376217cc32d0b561a342ee82f907a63eb217cc9f9049b17f4a0d876b2b9106f647a8a0727ee17f433988f50d1a281ca6b846d065a075413a88bb2aca28744e585e107a6029482b91ad10be216c431894b0ef641c4ab687170d4604c45f482f915462fac30285d5157e1a0c7fe833f05ca0b7c0e990792a0e098480d81bd0499562e2c69250aacb23d450394d713960f4c196868d0bba16ac7d654fb8a3646ca7fec58d1ffa1552a6bc0a511764e9455d54d584f609e49fcc7050eba06d24e5c8bb065a1a340528a9d16c611b49fc831d139628ec0ad8211103a20d43cb85a529a94fe605288bb153a4e9634285e127f13b862fe832d04224502503c8f50ce63b849d283d3065a084c2fe957b17d6176450353a5865a304c963c5d925653b86052832d0d1a19cc7708b6c91eb029496393a516de305459294d729f623d2aaec2e72bf553ee18e8a092c0629daa6bcc1527ee23d279acb6f1b463c4461493cd06c20ddc79a53f78bc2029434293f8a74b4d049635369a6420ddc1df862ca6b71c0405285031e8d4cde8399000a58f0294339935d16de30545928c330d922124858956114114ad625f8f82a4470d84aae4d2d814a140469691ab8e063d1a8a3ce011f06120c7b34d2d9a5a3f3e1948f938c063e4a7e5c0d525e934b6052850106723cb25f4c51d228d249e27f86e68d1320c483892228c9b181422d863083ab1ad432640a5814a135c3448333124e34b425f81d5065e3d4a4d1c3e102d646aa0eac927065e4d7434480a509ae07546968be9066612fc79586d71e9d24e634689a305ce24e25f4c4bf0e062fa4772d5ad02d656f2696c9270d1a1a2419981d5014a2acc1738d2d29c2216452e4d2d814a249c339963d17f1249e9ae81d5158e02945fd84bf08d61e1450446898d120cbc0ea80a509ae4d745fd8ac7164a0b0c2f687f184ee1ae41738691097e11ac3398e4510721dfc41793350a6214cc6968cf5035a30a461686d30b1a155a344c92703aa1a243f884ff07c202944a584bf09ae3d3ca3a8ea08fe3029449381d51296376c45d8abb0fe20a626edc68d2b3a31ac9fb8836924f0754052935d0ce62fec5638b2508d61a4417382772c5e21ce35c8fc12b6d1a260ea80a509ae4d7438182c3129612fc1918f4289f3146c8f142c38e06135c3398bfb158e2c9423584bf0d220b9c35c82771a5a4b1a0eac4f9065e21cc19991e909f2029426b935d0ce61a240b5909d06321c0c7a984bf05860752344c873066647a405284d726ba1a242f6868526be0c64821909d061a087c0b194f72bee585c4938a5d1f9609ac3138ee48d131c0c344487389f20cbc4394d319f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x159e2fa8566928708442ed8f2e927341c438892012a21237618681de858745e436441bd89664f5425c41798d2212fc23587df0ff212748e39002814b06f405295e902f1029646e894305862c2434880a5164a5674492c8370fe33e7c44740a5858602949a08b22814b02941618adb12862374339918323465672161d35d1286135c0de82c30bde249445d87f117f524960de85ef124a23745638ab30d1a0cb423584bf0bfa415c42f885d101a1f4c3fc8e45200615e43398485265a0d648c68abe85874d74492894311ba19cc161832d117624e24a1c8dd12862a4c17381790ce64d74592868d065e17f482b885d0ff255c4356494386564d7449286a302f223740de867312863f6c4c682e7117652540828a08931b11d435f8ac7042617f4346905710b63f0495c82fb02ae09d47e2866b15461a0c83c85d5157d252e1438dd492872374191935d0e062494351817908ea237433981310966468478a82e712732b149638ac6924b23740528b6f11762a72491c6d71e1d237e6c2954d038e189c01080ab049510eea8e843b09f923760de81792bd24d742ce88dd127206f418e935d0d0a237c1b080a502f2250c7ed935b09ae09f411186bf124a12fc4918b08924b09f47958f3306ea0ddc21d802500ea0afc9f349238baa0a3c3398923124a2fec34682130bfa415c3768beb10b6469c40383d507a23f042c1923529aa0bea46fd35d11ba06f418e81791fb64d6c34280a5128609f43398b1d1852237c5f9494384fa55348cd9233004a25061788110927305e446e81bd1fb64d6c342831d26ba09f4052867316de2d5c56d88df88d612fc19682130bfa1bb43e788370912494c72248dd837a05e4af4935d0e060294339850b11ba135c7c184bf17f22fec8b98b0891bb029428581790d4611d49ae870304fa1afc7a38d350cd60a8c815905303023aaa3c8c32d0f211c4e34285ef063a4d0a2d5c579089244f22abc5d5162513ee2e683eb07da4fb401442998d06155a0dec29909f606f44c68a1d2c3a29720dec4fb037a0a6418f8179014a237438988df2b5a0ccc10f85ab015e027c26b8d751ad212fc1978bfa8e2723740de8299063e0c9c0bc80a50dae1b4c36a88df2b5a05ac199821f2a1216ac0578713013e0cbc6b348df91ba0a6449c8a0891bb05e40de8299064e0c7c0b590aa89f705e40de8299064e0c7c23a84fb0db64a2c2e395ac89f70a640de831f02f205ac8154299837a05e4052827d05320c6428595ad02d60ccc2dd85cd043e40ac7c984fb015e1c0c32a865d08f611f446e910d117a3e5c21d803511be37cc4a048dd89ae142c95a89ec853306f40bc80a5064a1a1486b88dd0dba1b5c14c84d7128612fc4a58adb145a26e404f8d7524f63a924a5c4bf08d60294339832d1dc228ec2fe82130dda1f3c41b848520060d641b085790aaa29ba4a1c9ed16ae2c241268a5c91c3506c3b5429988ea1a8c9ad8131207a46c429e853f128612cc1dd816502d20a6401448dda1ae06f41928179014a48ec26b88dd29f2238456d8a07145923860ab84d7065a238452e84bf1e9e060475048e1865a1a3440e90df10c64b3a46ec4d702f2563446e8a5d148612fc28f8f8091bb135c05288dd15b62c244dc809f097e35cc93d8ea091bb05e4ac684d70d1a0294339832d2482252c23584bf03aa09ec13c88dd013e3c0246ec4bf08d60cb434680a511ba238459f85fb20b6147ca0d885d10b620dc3ef8fc11c8a127c24e881d05d6046c1bd81592afd252e1088b5712962e3a920c32d2481435e0de832502f2029486b94f9265229dc4a88b6f129a282404f8da926b6135c5fd84bf26d735cc9b2c6d71ae94ca60de93410649281e58489b9013e281a936c5e10e021b7a91dd35b0b8a41ea86bc1bd064a05e405290ab14ee2dbc504809f21ae1b5c8d884d717f612fc6ba95212c5546c69ad85c51f5d435e53b80a516de282404f81792056135c5fd84bf1e0335cca90826b1e0142ae97983390dae435a6f8d0d9103935762ee832d1ab9376e17392c88b5716ac5b74d5d842241e24a5c5dd20f122f6afb9518853b0a74335476d877e10f214cc06709c106f60de817912961db453b832f0532135c6ed8a5c853302940bc81bd0532252c3b68a77065e1a342fe905710ba1f4c35a8a3b131a19cc23a86a3274a22f450e8a6f05ce041429883610902192c246476d837a05e4142876d065246c23b6c179037a0a1405290ab015e1db46f883331ab93ff67cf876a9abb135c7958d5d097e027c4f64df189ae02945ab8ddb897e4d923b6c179037a0a149b5876c8e272dbc6148a090e262b1a3b6c179037a0a646f880a5050a42ac23a80af0d4622f44a5876d1bb616ac49c809f1aca3144368928a9be30a149ad853f0b8e57341894ddb814a06f40bc8285215602bc14c82f90d0a16acabe89388edb05e40528df118521db45634299853202943398a3b14ea460c4248f9f1bb629dc7dac68d111d376e7da81bc853306f40bc867312961c0c14c868d1ffa135c7a184bf17f20cbc2fe92d69867142c7e4494b82d649b214cc1bd014a19cc9b78b6f1866498c04f8a08837b4ca451680a5037a0a644a584d7161212fc5168adb1372027c6af927b1d05252e3468179014a252c351847515b61afc9ad923b0a7a376c58e5329853222ec19681bd0d1a05e405286732652) (ReplayFast.packedGroup 6 0x74c2b350ab8d0e1a1461c8bd7014a17f49bf449f8cda193c3ef87f9093e58343564f2f911e3f0c95c4b338bf614743754b2fa0a604c48b182a305de51cc46e48238a36532c4114b2b85ca0b7a58fcb1916062cac8758ae2962b112c1e791b68b134e642c44b0ba0024c9c9354aef8cf2132c34691da95bf135c7c04a95878e510a4dec2e70cea1aaa292cb1f152a26f45858b2f09861494599851509ae34c23f4c6d71e8114964de8b0b165e130c2928aef0c0a2a5456f87010dfa3cbc58a850d0fd2462a81bc7fb0a513cbe54a8701137a2c2c59784c30a4a2bbc81b84d703023a92593c4c31f4d2bfe22585131fad149656f83cf089626f45858513152a2bfc25e91b70a4a2c9c3ff85e70d061f4c3fc8f01165d2cc62258513083e0fbc25e8f811ef23fdcaf34adf95be3e7c4de8b0b165e1a44598888f16652cc69a08a9495bf2b7c4de8b0b15fe12f423587fb0f9e2cc42428359152a17b44de8b0b0a5e14a422485130a1a2bbc58a83e721552cc63398b2e952b26f45858b31163e4d74599851523ba2bfa518c68d0dd526f60ec8b1e9187178436f41d9965e4d7459981d90a2e591c9bf8afe918314448f143898a0a104a0eccaef2c8e182c59981d906522c7c1c48adf15fe230458a8511233242b2460c6a31186230457f86bf08ea3f247e2903d1b52055c0b4838f137a142c832894b152a19ac08286d10db63cba1c4caef0c162ccc58f964715fe0e2459891b114622c521c4c60b1666076458f83292c8e0e2458a8fc5209f063472843898a2242b47d8885a83b3182c59981310d46230446181d9209e42441c7866905120a1c01484b3017606640ab8ff3162a2c7c25d95fc83b3182c59981310d462304461838903f607648298669051212cc25c84bb071e00a405d819902ae3fcc58a8b1f2bfb1444afe8afea6171a34288930a8713182c599964720ee077c00f8023050e069c1c4903d162a2bfc58f8a31965e14449bf43898d4604c416e82e5118623043058b330712592c0cb80b900f2054c59784b30d1a198c42c84390bca28c2b25c6a302620b740a78079019e06640b8964989c2538ab23c5f30bfa4c4c5995645803e008c0b856438c6218d42f08702a1f7078c87d56418cd64b4c2788170ac7f08fc9c5563b878200e402180d121e158e67828ddd09063bd2087c149021d481e09e80e5240d58de2f1962f8e0618bab10d621229558b68308361264558ae1ee845b0825589e30a942ca17b116c30290bcac3f11bc28c9106a23741bc88d914aa187130c289852521861aa2b0ec15b1b57143c6d5561987a6202ab0bcd851801252635b8948ac270cdc9bb50658d764192a80c5e92a01403e35f900e8247017c091552f8bbe54ba9f3c69527cd489e35f9226a4d719f493545678d26159ab01c5e32c25574e2e395d2a0c319f483041ab850e06aaa74c70129d14c1e01f9306a49f15e42bd8573188520162eb857b249e20148cf55fb8baa56aaafbc69f24614cfe327933eabcf0f14233523587c217b491a55dfa8424084b0955d788b610f2ae7c44908b614942898baeab9b1f4c3fc8f00ab7b11b42358bf0a347468c8a555b98bce57daadbc09f149156ae1b09490ab4f16342ac55a580da119aacec57b233a201486a51a38af6468a413c3cf104d52462259490a347468c86a55838bce1a0c26586730fa61fe4abfd5ab21a93f760718fdcaafb084c17d54738d3e51caabbcbcf0a222f12ab6d11b0d8d237e0e388df2a9a0acc0368025022155965de84c3176155661a583708883181422055558a165632aa9c5fb234d54f628a91d09fcb145c7f2552f8c025862916c60524594f0e09c93c2aa3300bcaac940aaa1314c42ea94fd8d7217f4109880a85270a4c3c954dd8376537243ac7f910e953ce2fd851726fd15369fb851d0a99536633885d50a9148be9fb851d245d49162f792448de7437c431879720e611bc28d86f30b4a13b2903d2070215535e0ad95269f6f145c7db5473872a12e29fbc5fb0a3a1bca9f3c5fb0a3e1bca9e9c5b90b8218ba121c2330486173a9d2c38d0ae54d7e1bc84a09e0319cc78044f58a1613d29adc21904e54cb6a4e9168917b177c34388bca65353248df4ba187ba2e82913c53b244d48d627f92350dbd4c3e828914aa58f1b041898667292d40de1f3952f206d4ad62f2862ea4a71b3417d4b098c022c22149c781052505e63008178a48319ccaaa523d84fe0aec076930ea42714c4909914aa4770e3c1ab400b8f76002a913c475244d48d632a84f49013193c40452318bc21a0c47a51c788ea13f48e3902aa4033f04388923d05f5471e1f0850a9613177c58451c3878e119a814c319205216ec9af51b187c213fc83d51a7879e54f28cec6732339463609886a30caa195c59f51798bfa44e64118feb227145ce34283192461438ea4e81708d131adc375885d0d12216a86bc45b29f942ae27f84129e5f37b49e08e4c9e1f1a84adc4f0188d6577a6f9c089289937c68b484b49743181422d8ba1115e104a493c5ed124d375622494f298531a8cac74bf38c021a840bc4bdb866217f41098bda967f06f48294b1d90621fb42724b138912438c2724b098b1a18ba56dc5ff079e207a562cdf124dd2afe1eb95a695471a84a3d4a938b860942516c66912960fac27e4a0786d60d5a217c57b085d263692891c326a9)) (q (ReplayFast.packedGroup 6 0x174c367438988524d745f181590ba61b3c9ae897116f6178c5f184f90d0a21248588ac506b22dcc61195f5175a116c1ee838896e72dcc9ae897116f6195478b4bab897a49f25b9c84921624d744b88b7b044613e43438b731756308a5b9cb7317c52eae0ab8ac506b221247f8935d12e22dec2f182230d0a193c1f0816b166e084417f83290e060c94745816f25ea05f48134b73abea435c5d64ac5a6ba19b45f184f90852213c3e989751816214440681590ba6151c2bc8849216225c45bd86850e0642f45d695f518460f847d7816b02ae2cdc5b98ac492e34d745f1815906c20fbc27c84290ba61a14336897120fe308c428884f0f821f4cad58975175a30cc6054b35879a13f227cc15908524c3c59a84f916412cbe7d2907324b113e681c8bd502b21a1c32b832f111e17f485686950a3a13e45c8833322c604c482991e9203e43641518ebc89f340e46108bd5179a194c214860502b2452c42490b117561a1c33686570caa0ccc86b8b2f2296174c4f9922309f140e66088c21966a2c8432a816b09fa1734ad64bd5a6ba30c25d5c5e52a6e40540ab83cd2a212ca6594815896f342b437785a7253d13e65b284f916b92cd69ae81590852174c33690d118612a1e30190949397084c55f4971a296213c3e988510f8211b41b092032926148c24244298d0a10a49ae8c44904f2a0c8278b8488530cbc3428429184205645f08bd50bfa25c459a89cb0ca62eac3028a870a621ad45bc88270d0e435a5bcd5372106055c81c4a878baa175c5bc9083150d272e35a853107ae272c40585d72a7e2a1a4e5c3d70a3a11b43f784e488531a144b88b3517aa1ad45f081590a6219542148b7906c217540b5953715062a1c5d58a15013e0f3c56d89ca88531a144b88b350d0e194c214900521ad30fe1ac960288530f843428971166a17f45ea86b517c20564298864f175605ac8499537185e30248ab8a87097a1a5423593e70bae217c42e880b0ef61f7c24e837906fa10a461f82670c02483a763c35912eb11ac8364971a1b6209e0ac868516f217545f0836117aa25d44b885310cda195461788271842144476350db8d0a17f45ea86e917c230bc38186ed1a861fec50a91f50682302413491531756145c7ef852902b612eca718c209e5311b4acc4ebd915e1c847948ebca1b3195432784b8a1932a0c0c48e51170941b625e8484a08f1ad42fd83cf10161e5442f924b05f5209e5bc86b5185e2e145d585fb0896209a81cd04716f13b1e1e9846d0baa0d8435a85311616400487587ef0fda20343e0880b0fa641841fc83f50bea12340f783b3019204f42c44bd58d0a2f541068a8697b30d84991926a97ab1a14109953f16692e1628587be96e70ca48c644f98d2a13e2594c32d0cda4ada57ec32f21512526acb9536921f11b49ac4567aada418219ac6b30a622afc428914a82b31a1c0ac8335174630ea19ac68702b20cbc19a8b290ace0ccc8f490a714f50cd634381590ace215c5ea415982b21a1c2b3866d0c9e2dcc5c28afd121e2efc8648bd9066a5644528820d26ae2522487c1590d0e2e1457e8b73121e2434b098bd9065e159c336868d17a717f48df4b8596e6056434385670cda2e148688bd8970b0564343821316e6159c3368ec7177e182c19c8949970a1b1c42489490d322f4a763cec702ae1954a8993129d8f159c5b98dd5a5724364a0e4b738d0e05642b3866d2692176c5288f9f16e62bf4ac88fb517b12dce2cc85a106561bb49ae8bd88c93213c3fc8851102e1a3c33686570c9e1594aad86aa82b319244248f9f1f6a05624c6c66d0caa2632324c5670cda1b220accdd5262a0562094d25126aa04a4a39416d861205b4a0081bb20d905660ac85670d0e0ccc59695f30ace084c343815906521acc336865516e6176483f92531092192456d8ba515063064abd8a0c96e7159c3438159065219b432a8b731d8e306478bc3e109f93b1e36488492ad6283263bd52d207241fa1bdc32b0e063cc20accc770d0e2cb45068567248e213c10988491fe21f7c4ab895b0d0a0a3c32b86550c9e1c0c95c832b02ae056c0ac8f3105f6306415182ad064a192c3228a8305ba414c78b8ec704462e9408c8c0105d2535425f837b094131de2b386870d0a19b432b91e914fe465c42490b10e06436c1578a7f232e212485888510bb625744ac86b324c64ddc3b88a0d14fe57245b9820d1832435c5d29551157e05cc63b50db861e3d1c0ab816b0a123064aa890d7174943263468567215719b494048578bfa084c1988857248d375605285670cda1b249ae91990d0e19b42b386850e0642ac26591b7165a1a3c32b884f10a621543fc87150e2e4354356857905ca375460c90db219230026eac68712ba25646ea832926ed46de265868f0656491c427885310aa1fe438a871721aa15e46eac52f1baa0d028ccc6870ace4d7485585f9065e1a3c60b8566a15719b4b1e8c369ea70e3c25c4d9384d24132696d0c104da0d0261cd05323f220ca61ac4d71ea5305e82b8bffa0a2491a2b3c6850d0e159c61e860317fe1a1c3428567187a193c37f4bff8d0a1a1c2b3833918792f5e40e826b1b252e8e3278d2c8acf1a1c3428c3917ae0294265866d0cae193c346888f10be217440b87f921aa1ab42bc82e52156145c28a851117462ffc60b9251026240f461a82df06f2) (q (ReplayFast.packedGroup 6 0xcb41c48685127624f422c868d02b214c4147866d0c9e17542fe888f10be217442d880d0ef653f43fc906124d646741e783d107aa15e42c18c1d173244944c681d317de4134235826b29aa21ca0ecc3290c9105e61c481590bfa07640bc832f085d05e624580b50a360e24346888f10ba1fe442f8771016a1a1c342817921de0ccc8f489f514c6435cae48b5e8917116405a83890d1a0564342864f111e21743ef87f90916124425f846b2006391487785790af60b943028c1d06664e1c2b985ab82324d7a245c3890d1a223c42e87f90d0a05e45f741d988b202d41c4868d02b21a1432a80a518d6145c2888aeb163204a48d181d888b3122c1c4868d0d0a2f3c12a866d08b1122e1c4868d02b219b424580b50a2a145c2d586850caa2e245dc8aed170916ae05a868520da55da2bad063210e0de442e84af0ff2470224fc6050879122e2e984598bfa0cbc8df442f8d1a4c3c82b435d8b0607b483740b587121a3405a82678bfa1baa0bcc33302f102d60ac930f085e0e241338ebd0c9e05641c4842f016a0cb43f3885d0d1a1fe42fe87d310be1dec33686a90d5a15e42c0858305d657841ae442d87c23fcc7d7435d865a2114826803b04da3f7c5ed80e90106192c13c835d005a00c4245435d8e361c1c1ae848484cf10b41c480b5065a1f9c42e87f90fa6217c3bd842f0b561a340ac8685051e19b432b86550c9e25944b18459180a04c4abc86a90d5a16042c182e505d617f416f821303a60984133826d21821c3c7ef8bdb0e7a055c07480830c9609e49a68705183a0d7441a810709151166342842d12c625941c480b5065a1f9c42e87f90fbe217c3bd842f0d1a1ad40ac85310cda195c327846b2006391490e883121d216042c182e5023209ec2fe82df0236084c0e9874704c209b4860442d871202d419687e710ba1fe4217868d02b219b42bd8ebd0d5102d621783890d1a0564342866d0caa02d421685250af6433c42e87f90d52400c2e8442d87121a34492868507120ccc465842f0d1a05e4602849f10ba223a05ac42f07121a3434286570c9e0cbc3f3885d0ff202d419991e9093e05e453188472ab621620bcc66d0cae195461c40b587121a3419787e710ba1fe442f87c70ef610bc2d583ef0dd20564342866d0caa194c32788d1119a17f43008179161e55e435486ad0af216042c182eb0aea58dc2b9925103a609a41bc8af304c2099410585af016a403c216871f16321f2c4728458885f0e24346888f0b560e2434686e902b21a14327885f0ef610bc2bc857b17ba1804892963703a609a42fe832f108e413452b953f160510be42e87f910be0e2434686850cda195c32786a90d560b9421782df02622c7a217c685102e0b94591833316060cbc2fe84bb0ef60e242d586e902b21a1c32a864f03a60b4c217904d17ba09a430096370e4212d458f4b238d0a0e2432b9053163f2ee42618bce95db0f847d7816902ca178c34386850caa194c328864f2192116ca4b8605095a435c25c9293008640e2473d0b123952396afa8feb1665226e8a7919c8b5741b41c4868d0d6a056434286550c9e16ac576816b2a6e2a0c2fe86eb10be2c7c44d8b2311ce2394ae14b238d1a17f4375885f101a14c4830919d0af22c8a44dc16b2a6e226444d95c296471ad4423820d03a6554c8928ba6963f14c45a894df14ae4a0c5c44aed8b561a141998509065e3d522d5d06d0712056434386850caa2c8c84a85ab15c62c6458f94fb0ba312ec4198b0e8b574254591838920da1a340ac86850cda1954327832d0dde21743fc8aed0b562dd42bd90030d5255e45af45ab8d0a41b4327815907122c8c84a832d0d1a2bb41098b670dde21740bc8b5f026217f41c4868d0dde21743fc885f0f8e1dec83686b502b214c4342866d0caa193c4c690d910662d041bc84bb157e0f5c21686a90ba216aa576c68d0dde217c406885d233a42ac0bc86ef10be20348308aed0af22fbc9289509079e2e62855cb7515da307284acb23071241b434681590a621a145a88b03178a17541e9832d0dde53f442f4b2396460e24346832d0dde217c83681590a621a1432a8b85212a2d445c485d5079e53f284ac3890d1a0cb437788610e2a029475e852896471a148368b03071219545918b8529e62bca3f8c7f1109141b61c4868d2155413e197922a9d7b132c0524c21871e10f2465d0cf10ba1fe440a838902b2195c327842f2ab6467a24fc389097e11ac24f44f98c0218145d34429865a1bba1c4c66d085205642e9838921a20e2427c86870d0a1954329864f1842145c28885151d7a232c4638af1162e2c3430290c9170a2a0c25c900f21ae02540b29039871e439275ec4f90712308428a85110a2e1a1432a8ebd17da3e96199918c9d7b05ac8e38a8317213086214838902b2452c4248f9f1f392f561968b78958b1a544f94971a0a242b21c4c4f926ba2f8c4b88ac5175a0e245448849216257d461195c1166e4d7421484f902b2174c5f1897110a21f045628bad2b562dec42490b12bea308c1f08ff10caa4ae40ab84fc96e7195474582b3280e13f2562c97110a220349ae8389151210a40ac85d30d0a19b43298651158a525c381845b0c0a179431691530af208dc61f8546958b18149ae8389151217945f181590d0e1a145bd83610e064da42858f6692e34d742148be302b2) (ReplayFast.packedGroup 6 0x152ca4983f9019206840cf8215171649445dd86911036128435681372239085615681ab020619b40ac8389016a11640bc914b051e10bc42887c12926112c5e8419f923e246c27192ad08e211cc5dd925117162b6c10a819f044a4fe20d0c15903560ab4081866d071202d422c8179051e10bc48f891b0c9e18042bc857306f2138c2c185810caa12ec35281a1255a20cc5dd41a18ba6452c42887c107a60fe4a4980c9101a152c42490b10d6614c41a484e509d6484c291807f01d2068438687090ec21f2c0da849d08ad10be2e986b30b0616042bc853108da0d8483f85d118ee21444278849244620343e087d3216249acaec949324ce3ca424287c9200203a4064807f027a10bc08389330e7a49443968901014212762128225234d11662c1857b0b020a3c5bb896d12d22f7c217c36108da174c83f8c7710a2213c911880d0f821f4caec949324ce3ca424280e9019204f48b842ad820605640d585d3071215ec05a8685055a2ddc60f8bdf185a3af4367842f10a2301c3e095ab18662ea20b6c16d23d10ab6342870302061a1c32786010af215cc45781590d0a142c7b385451da60ab47a343358c5a18bc06f8466820705640d585d3071215ec2bc80b50d0a040c19a8bc7183e180436788530e2a1c0c2d5433582b20e2405a857903560cd42bd8bdf0c0212742f190bd0c5a2f445c584490a1e1164295433582b206ac1c4857b016a192430286011752174c8a583351092083410990b1150a25242924649871215e40d581592296214c38a849d0b57178c31680a51d7a15d6224852e893b1a14381442d8e0642f21c9d537206a2962081c3e10caa13f41c48159016a15ec1c985e317be25a44b683e107de06ac2e985830b021a1c0ab8c2d1d7a1b3c42987150eb214a42978449142605d40bb81030136032420b90f9115e144c81e8c06872715e4327947b0d0e22bc1f085790ca2193c2f18601224a408c1c98631082e4e0c11b91c88727193c2bc912507c219442f19023034e118c24e839300ce59221c9c393009210b224ec3e10caa13f434285790c02193c89283e10ca2178c811845b08c60e5c00981570042135c23281a7009205640d585d3016a0e2483e96370e06472411a838d1d7a3d0a1c6cdd516090dee28989da83571a143818389016a1a145f28ebd014a05642bd8c430c0215e40d58c2506f62ebc28795f521d642c40bc87fb0bc618b4224911e86f7494485e8c0d16fa14348d941ab816a1a142bc865503562ebc85e8b8483570e2405a868517ca3af405286870c9e05640d588af0af215ec62191250c020dec1c9838d093a18b42f18f5f16f9127620f8389016a1a145f28ebd02b21a1c329849d17ca18bc2f285e3282a2a2c80f8b7d271a13841b08d6b1de6089c764449d883e25fc4c080df08ce403c0d3842c86f70de43278601016a1a145f2838902b219b4606869108d6144c24e837b0fbe1f340bc87ff106e178c861437b897e1a443ea42a381a247220d5c57b188618049274179816a4c545a9838902f22b9447488ed0d0a2df40ac864f2296213c42488550fbe1fe47f8871703560ca410982fb0c96191413d860105462d8425f90031c8a15e42c0858305d615cc1bc84a1023634b43a342a38caa05641c480b5262a1a145be914b10923fc40bc8ae503560ca410982fb0c8a174c6ea8157109e1fe442886b30a6226345a185ff1396202c59a8b68835705641c480b5262a2d4c3428b7d229605e457286570c9e06ac82982a306f506ae5b0846b0d2212fc42787df0ff2400c722857905ca18042b985ab204d05e634281790c9e02d49a88b7c82f30ccc05a864916a606ac34291e9147a05e4284857524de53e442a8f2d1ace1c5c1568ec5044e0d02324c64f26a11166425914a835702d432781ab26a22d4a0d5c459065202d40ac869911de2da4475914b109242c42ba815702c6059ca889551079a2d0c3248029043a0c3415681aa8aeb195c0ac80b523d228f48a588510ee2174c3428315061e082c1578509139e09ac3818e011cbe05cc1174459865202d4327935102f323bc4759376816b05e405a838908b2145c05244f9a9c640f41dd883c82f305e4342865510621f1c836884502d613e45af8b4115c604a4196857516e913e637486850e0613e4197838908b205e432a8ebd0d0a2bb44138c3489f305e40b4816502d620c434286570ca6193c47d8af317260cb42ba84f9174e538c81e8131231a403c9ea951505be085c80c4845950613f41f08b408f8f0e2422c868d0f8e1fc483f47c790621f1c19781590baa05e41c4868d0a621a1432b884511f623f45798b9326f2424c18b83cd1f5a291a422c3ef02f21a1432a8b848f8f0fbc0bc86850caa2e140ac838908b20cb43e385d5106205e434686b50a621a1432a88fb11fa2e9c5c9903d072617f4447821310be202c40683cd20c213f42bc8ff303ba551a418c38908b202d428a80a48f8f226c84346498c121a1c32a864f07220d5c99085728aeb0e240ac857b0d1a19b432a864f0ae9174625f842f86c241fc8dd8d7e82f310bc5948178885f10bc05a838908b21444052442f8d0a10bc5b38179065a0e2434686e902b2193c2fe888f10be21743bd87f90c9215e42bd85d118391926342838908b21a3433686550d52400cabc8bee8ba3180489296370917074c6c9442f82f2)))) (q (q (ReplayFast.packedGroup 6 0x40e21789470bca0c5c4a283f7020630445b59537043250040e38c2702ae06b42ea9523179910bea9b842f089f05ac608442f8c0630c43008c2b0d2618145ce91e9065254dc0ab93f710b641c4aa88bcc87ef47a41fb833718610fde2f28945128e0c5ca9b80b50d820fdc349869518562fdc91e853b251606ec99643f7885e30bc7ed83f6885f47a419483f70a7614e46158c2707f3174c94a43f7a3d254dc4a3894529ea3044194815704321b04a4b9059173a0f349174393a46e2f321c6c6bf2ae90bf6325864306621e6417e43898c96190c31e835f865a532499494d10d8d0d761f084ff28e90d6e75e8c31097a302a1a4c193011e065a184c0b5006e00d415c42f788ba4ea2157d11517350ab605a960684db02d498985bd263108b6b078ee6842b055ca9341a187ba575a0b6c03f21f502d65d180b482b30c249ba410382da54da074d197214a3f8a05ac103016a06845a9868517ca03a41c481590cda08545e3822d055e2c12116c0b5020606845a98215178e0f840ac868517ca03a433683892296213c3fc90930559085605a8103045a29643428be502b206845a980e90cda083410a422d820602d41c4868517ca05644f485d3045a0c5c58282f704da2f1a17bc15901d202d4342810317ca0e240d08b530cda0abe1f085d32296213c3fc8dd502ae3ebc156cbd1037a2eea116c0b5020606845a985f101d219b43428be502b2452c2e98851101a151c1ac906f035a08b45e383e10e063a2c5b9816f25e908b608180b507121a145f2815913d2452c42881a116a6174c29886530d6608b45c5860521062c14136c15b071908b64e58abf160a082c82142158ba61acc298919724c6214404d880d157e151c61f8b8a834302d4342810317ca03a41c4866d0caa2f448c1884f0ff206842258b8b037a2eec0948bdf0d1e02d4081866d071203a45e8868517ca460c42787f9037a2eec0d0844b1716056422785d310a220342a3865507de30cc5e3850106be247c48d864f0d521aac25d8523027e0d74387872f241a4b046dc84b303063a9a0dec691209106860ac866d016a1a140818be5230621443e083ef0ba619540d0959b07ee2f1c1e684f483431a1407483ef0342142c0de82151f1a18a47be42158c4e18ac7bd41bd9dfa3c2c3128f088343026c1c480e902b219b405a868502062f948c18851101a53640d683ef0ba609a41138a5904960abc18b870313d2142c1c681731c01067e830880d107e132c86a8643231105e60d28220820703a41c481590d0a19b43298651014a3af40cf85d30d9e21444278853101a1f4c3fc871520de151c35486b1035a0d6432182e5091203f415981790bc606840de81030c52184480785cf07c61414054841482070e240528ebd033e05642e986cf10a61c540748851101a19b442787d30ff21ac4837854706b21aa43218489035a0b9407e82b302f206842f186850e06194c3288f8d0206173c1fe862c820703a4342870307123af40cf8f8709ae06f433681590ba61b3c42787f90d522144406906f035a1ac417287d30c86122407e82b302f2178c2a383590b82185c20b824502060c920dec3891d7a02940cf81590ba61b3c342870310a61c540de85750c6906f61c48ebd0cda02940cf80e902b2174c367884f0ff21aa435882e502f2178c34287030d1e400c4298715016a14bc22486330c0206f460341a18bc617340d08575082506862e686850e06178c0d08575082d06f634386570caa193c09882df0e4212e20d0c5c30bc6022c05494c6833f02d43428389014a067c61280e902b219b475e846d23122df428281a12c162eba0d0c5e30d0e1a1432986510c0a116ca4b9615174208dc0d5419f8caa1a140ac80b501d20e24052819f1d7a19b40d08c0d200620fc41c8841102e1f4438a897506b2573c0de86050c0221345d741bd87c2178c20b86530ca2403ca1681bd046e4e220dec68503571c0c31941a181d21a1c34286570caa193c09894e3207a1c0c0de82df286e45543908eae833f2df45c285d520c20d845d7880f0f8652420bcc1590ba603a405a83890cda19542b3817916ee5074347884f0ff2400c354957916c1040e33686570caa193cabc81310666490c35840e9816a19b41478159071206ac156810308b205e421780e9033e48342878bd0833f19b41478159071202d40d582ad020611640bc842f0a621acc2e983d322962144074815707262c140ad89e881d305640cf8545020619b41c480b503560ab422c817906b6452c42a8717109242c442787f90fbe21443b8828f085e0f4c32786010af215cc1bc84e30ba61acc5c5925117761a44956921309d603a40ab8215045a2c140ae82f703421a9c19f422daa6e2964106826b0459085615681030cda05641c480b5035611640bc83d32296212485884e3051e10bc2bc925117764ab427586b30d22484c074819f06b6215438b884f0ff21f7c32786010ae60de42c1858100fe068435384c700fe055c074891f12360854582827905ee1c1419e826d0e1d0856a9b8a59013e27a20d0c0b507121a4448f891b0cda195c32784a10d5a046409b82e502360b743a183330e0e09e4582419f855a06ac081866d02b20e2405a845902f2452c42490b1109e1fe43ef88510f822034147842f123e246c1e9864f0c0215e42b983790ba61acc2c185810a62) (ReplayFast.packedGroup 6 0x24e601381dd073122562d994b28f3f0ccc82082e5112a00448b181fb03be1a64142806705e647a449e80b522ee0c640ab81d326a60e4c3bb893f12f225fc135867312721e7c1a147778bfa0cbc1358777224124f648e888b2592245244ac065066641040988785a5ea064a1c9c3330d461e14199904105ca0a149a98fa5127a0e4c535868d149a1f6e3398ebd124a1ab21c9c3930d460a14199910d22c614443ed88972ba65744945905d08d2055c0b384e722d241cc0ee8861219e2a023edc3930a22458c199904105ca074c34687db251611a419788e725c518de34685110ce63af447386368fb714ec29c95d311221f6c44a4393850a0ccc9a98a670726029452749419d7a1ab249ed163066641040fd86a3050a443444e8a89127a1c0c8b98ff905e64bd40a989410da21b4c7424941913a1a8c142910d24be1b5c52c8ebd1d4124f61428333132a458c82081fb0d46443449e902914464f347fc902525ea374c0828a58927b2274142833326a61a8c820910d127a2a241728a8b0cde1b2442a87170686250405a95d10a0a417412d8eab02fe36ea4a0cff9064e4bd4745493d913a24f438191731ff24bd474686d71cfd24f67478f5725ea3fe48b985049277252c7e9493388de47b2491cf791b72108c7b8491f9b6610ac7b6491b9efe3dcc2118dbc89b3018c02f84d892031814024804307ba431a47ecd711caa05cc6fb48fb8d1e4022476c5fb146123a61eb91ac91bf18149a248d1a9de3fcca7848cd806e4032465c20d21b9226e2ed832f250a4b3a439c68f2b392136626932a908f011402484b8908b464c05b48338cf24a02418c6a3050e19aa413c9231e351f5624984991c611f2e05580b10bca50b23e4c4270e611f1e02494668f3317bc373478f816a0c7415b47219ff24bd238cc5111f391b1619693fe8c23507c38c94e484cb40bc258425f84ca169c12f45ab8bfa185a2c1c5ef0636086494386e68aeb0c1416e418b85b6062c16f449d88de54d2081c49d179a160c61785ab0726304427f86c51862040c59085750c7e1a0456192dd14e64c5c86f91b12c36218c308457582062c843628c31072630442c18c2f0b560f8427f857515864b7453982112362586c5fb8b9d249a4f9a2bac3931822160c61785ab0d8a30c40818b2104ee15d48d88bf689f313e49138faf07da28b22d5c72115862f343408103164209dc2d582fb21be218c5b586c51862160c61783931822421c2ba8c2b17ee1a8423a812924622e7461385d520f11c860818b2104261c843c78b9c8e43040c5908583185e1c84922831d016a2dac3628c3120f21754613954d038e237c13e802512820aea3c7c1031642160c617872125ba3f6c2f086c518620e4c60886bf128e25141f386050b9e085c10d8f9502ae13c417f906521be1a2c431888e8e431b146188103164229cc10887211bca1daa390ca052b922daa14cc58d05311c361dc839a8d8b160c36244c78d2e131a2c1c5830c064c4c2c146cf8d7e571427e457588d61a540ea445d83ba4afa1c9c3930d9e11721c9c103164228140ad857520e60e4a22ec103164228140ad845d186215d48398bcd08da13ac2d785a510691c2623691d28d9f1174618851d173a1b3c5fb8947128a1a4c615839524f2182409491690de70fa405d84468d9f1174618857520e6040c5908a0509db0cb428d869508de056c27686f32ad11b360ad91fc8d8b4d04617445d8aea41cc0818b21179a28140ad955108b91a1629885d320ea452a328c6cd0601192629d85390b2d160e6188103164219242d08599065a1bb442485828c9330c40818b21065a30c42fe8c3102062c8410986178f1e185c31f8aca8c2f415c31c878e8c232e7482d8bf68bef168417d45ab8206084c590457590c215d42d58c2f0bee2b0c922870118621844322888e8c2317dc56185ab185e15d492287011862040c590832d0f2e55f22fbc10316421e5ca0f45ab90a6160e9238bcc8b0317548f5457594e615d43cb810316422184195957d0c8a223c9798c308aeb040c59088610f2e214c195957d0c7e19148cb888f185e1c046184567a0e621843f990df17a9152e13b882d0cf60a4a26dc20303950a2e145821d0629040e1998102889f50b405441038a96040c539826b093a159c6178319089e3fe4a9d92f51ce1113e2a58567185e0c645618a0509b630c42fe810314e609ac106844f093a251c4a2828520ba414c10f821d17ee1a54447885f0ee21deca72954504c2309c5b581d30d065404a8582e08acf136c618810314e6127428044db889e136a2a5c44f213914062fe8fe301d21e7431c930c89eb0f4c27a444f8a02113a2a3d1e11f7d14062808c31066e14047c98c308a03138c280851d0a362e745fb85470a0625144a3816302ce417c36083dd0c0a525c22d821d1fce10f22a3c5010a3a2e742a381032c35151e502849d020629cc5b594f92b8d140624e924910b641c40ab839289eb580427444c78bee412a24ec32f1f9e30c2239c3eb06ad11c6237851b0d2a3eca14bc681020a0a5a081c1030df230ba22cc5d9243d040e0818ac30cf61b0c10c86c106664174ad681571f2630c43818c110d92212485886c325020cbc321950308b111763058b9c88b330bc60887a3173a1b147ab8c2b0a0e17c4809442f862e54dc13f923327be466a1fbc0890051)) (q (ReplayFast.packedGroup 6 0xc869618d0084a70c843ae825302ba2c8c06b82452a750c8612980332ba6057410482530b7a16d419089650e0643b4319432182ba094c10485bd0cce14e42da853f0ca64eec4b282bb254a06aa129c15d0b8e14e42da853b0a7e15f419082ef04a60a940e5829f04a2255ca2c857492af05742be832104a60a7c3aec2eb1a0115d629c853b0b2e259431383c90ae9094e0ae857d06420bbc17585390a76094c3ae92c31a02165c4b283c30b8a16d420b8cb718a233b467983f3147a089c5398cce8ebb094c2be83210cce194c89845758b8a16d420b8d2518ae345c3ae857484a705742be832105e2171c2da824f04e2094c31393968ebb4e8463c42538b8e16d42be832104a605741508aed04460a3c1758cbd198e31d463e875d0e82255c1628a2d27de32b24abd3f119110c860ae82eb0b8e16d49dc93bb22560c84680457d8afa0194ae9457d82ba0bac2be82232a7609ac2de85390b6a14ec66c820912ae165a2bec15d0b8e16d4ae9803700ce2274129824f062e432a2bac3f316a5136e6248c97044e324a1ecc1cb053e094216dc17d05c505762e386670b6a136c52b82db193a05741278327064a0c24ae9415d94ae136c64e803307b215d40ae82230af915d652b8c9d00660a3c57543d98066440c32d86670a7e14f4329903101120ae4014832301e615d20aec03314ae32742be8a571916329c0ae86670ca6196c33286ce82bb00cc26d8a57193a199c329815d05722baa0aed16114ae0b6c26d8c9d05d614e429e80fd27b64f845438af3143228344d6911b062e270c0ae8539141a452c4248ff10a76284c4408c99192e256c19d85f9042655f434283d929a92bce04d80330a72056c0bd875b10aa574c59c914b16592a1e29c80fd013630646128a012296214c3ac817a85b70bac57984db0cb6199c58c824515da0b6c19986671632136c543830906452ca60fc907696332a2c26d86670ca63c7c1934af39a0229ce3138d0294af29cc52b4ac383fa077a539c65b0cce2b0c16e8143033601bc5394ac385a636fc90d495d80e201bc324495b83da07c465944db89b6294c9d18b2289b7136c1758d01040629cc64e44db8b7a14e42da853f1502256c26d962e92b70bac0e08a73195a070454085bd0b6a19244abc3c7035524f6659854519a515fe29d853d09520e6a175c57916462bcc29c8ac318762574594895d0a722b0c61d89590a7e0bac0e5893d0afb574c19242eb85d614e4561895d12b230ec2bf86a70afa337a2bfccf70afb2a0454342eb8a722b0c61d853b0af225745458c370afe15f4579865b0cce051c594895721ee09c483b910505d5255e2de85b5078a1c0c31642eb8a7614e461b85f904d219bc4ad895714fe09cc2ed9197041a02fc58c885105d60b9c3b8877b0e3a08ac890876128152ca629c866f0cb6199c13781f914fe0b6c19480e895872574579865b0cce14ec2e98b2904d22dac620941d10aa1c5c56181f905b60ca41a04ac38a762dac620857912ba2d9c594910315162dcc2de85b50e0618b456193ab01be0504a34493d8cce14e429d8653056a24f41738cde96e72a043818d02950f440c32d866704de091483b8a8705b52dae4ae8b2915161c0c2bc85b50b7a18b42bd853b0a7214f40988c0b1a062a0465f85451a2e0efc1b8902108b6347c1be8bac96cf25ac2bd89789683576c5bd4b35844e314a594c579164716d42de962e96432a242bd8a8492bb15e42da85bd2c5e1c0c4ae85790b6a16f43168d03150232fc2a293bd1a2d25762bc85b50b7a1c0c31682050a7214ec29f8c3712ba347c2b081df1991257629c895d12b2037c102865b0cce198429d8653077243dc87893b122dd2c6629c895904d209c453f919710aa1c5c19e832b16312c7e89b914a9633574c5964af38a7214ec61e8c430af63112545c53b0a7e42fc60d4a878cb6171c33385b5049e2bb413782df150e04ac5454aed8b8e16d4127826f20ed2baeae9832295b707f483b4acb8cb6199433386610ca606140c0916c9587199c32982b90a7214ec69d8cbf19ce31e4148893c9517063c8b34a878cb6199c29d853f03be062a540c5390a7e08fc0ff81ca94e741dc52bc65b0cce0b6c0c282de948f32ec2a28d10946303cc9fe4a2d98ce342412e8cc6940b0a2c08149cbab5e21fa4c6c58f274925961e38648927b2b3c564857b15991dde50b8a0d0af6284a1c9cad1143204145f243158b76170c317428b814a2f4210fc3c521e901b64b2806d066641040a581530f3e458c0fd86a3050a443409883150516578c10f893c80db0ccc820896502a601d43cf91630d460a1488693530262059c0b1893d072601b43bb870322bd25d633792808eef458c3cf81670d460a14199910d208204c44b2815302c624f403682e503a653843bb496d9cca35441138e7692d30294081493d8d460774a8a8df080db0ccc820896502a6053c03a828526a604c4351839300da1b0c28288dd8e063aaa1c9d3572c6101b68b18333208207ec46e8965029e0bc403682e5050a4d4c49e94e1072654ec4b4826b1ced25a636b92b0927b1c0c49e49658f3e458c199904103f61a8c142910d26a60bcc8b991e90a0a2a1c1c9870304d63c2c75580db04e5258e2ed941c92931a4c41947778eee0e4a4a3c747023d25160828a12927b2f9456885052c522862145c28b03bd) (q (ReplayFast.packedGroup 6 0x239427f89b696672dac2888f8e833f1b444df89b30d0626ec33686550c9e15e45b390b513861a345a084bb079226e4a628073028e1aa40cf8597097220dc4d783951f3e13fc4d88b33136d2d0634186d10af22d9c85a89c3137e26cc4dd80b50cda195432784af096622bc7de8b4101492dce2ea932496832d045b5c19f136e13fc4d74b678da226fc4d98683137619b44da846b097e46244d784ff1372135c4db850d1f092d062888f689673142c78b8504965b33540618c6495e700cc579473d806614fc29e873c9653517c4154051833a0144a084b238a7614f4a474b21868a0dfa1ecc1e103e607d40f783d919950ea61d490c087b3171c29c85b50a7e32cc1ec93b895db08242b64a31979615ec5e4475d814a2aaa1bac0cf033500060008aed06e9158607393c286eb1d7400085390a7a3164a2b93bd164214f465183750192312429c93db194d0dd65918b2906ea325401f8cad19460ecc64981ef005e28c438e8767192a32b40f78539115e15842c54a31a71e329409c93f286eb32b465183b318da2cb462480c916420dd409d813d193258ec65243759646324c5948c95007e32b40f7802f007214e429e871b0e5228c46458375288928c65948c95008614fc29e808f146200a463d80e1260d0dd61f78374966b06341714b2da88210346534b23a77a2c845408c9c964316f42da8630963308248124af38a7e14f4021808700521994333818302fe03ea576d2ed27352bae09a8fdc950f017c0cd4a5780ea4e6a3aeca570eb929ce8898b9694af14e4000853d25da0dca529cc8714a6124c24b8c8294a7346424d8c848ebb02cc000865b0b7a1714332853b19561d742218ca3205e109c650938f194a4f5c2578493171d1d763ae8ca6945b1b5c283493da6c6058239ec04324411c360f382ec8aff102428544d1851e3ef21fbc409297907ee06a9007003a4bfa000cd1115d600020dac149295105be021893c820f14ec29e870c8003327c0838d0d1a260004638865b0b7a1714332853b0a7a05240cd8071019e05bc6308443191e109c1cc817d1a1612e4640849b171d041e6868d13000231c432d86650cce194c2918c9f1a1e5034083416f800231c432d86650cce194c0ab81078d9e17142da92ff0a0a140c00e8fdb082e05bc80340a98e524faa001c4d11d7a1352000cc9f0002314c06a8252800307ec001800102e6323c64f865b0cce4f22004c0db04a5000e0fd8ce101fa07c40f68cd314a632e2000caeb1a1a07ec670813b00023204071800918a602a4083800301962a2c66940a983f6338429c853f051e0a4465c8ced0492073a004c0011902038c5758d0d03f6338409d85390192000c083828f05224ecc65c400381c600f468681fb19c204ec016853b0a7a1ce439e874121820e841d28d0b28c20e6a000caeb1a1a07ec670813b01fa00b4333853b0ca6011452b80a90f121cf42bf800118c200ec38d875f000632e415c82912832041c64780e1001206d40dc83f718a6089c66989a705da28b453943f78a7e14f401983f680072bac686857f005a295c0fd8ce102760004630803b0e361ca4054873d008a03f429c853f0a7a00dc5298cd315da0a3c08380e1000603940148c8f0112314c0508223203e2a1a576c1fb01fa294c6698539057a2a1e12c8cc480032bac686857f01521cf452b804503f6338409d802d0a7214fc5798cd3000232e401b8a31191e0394083828f057a4e8c0e78ced198a34541118249150e314c3948aec800302a439e8af319a62bac686857f14ae01140fd8ce1027600b41489419020e323c000800914621c6c019875f18a6089c0da4af383f6338407e8a53197250640c48c8e8aff03146308183193d02a657580a915d6343452b81fb19c204ec01690c1007e33142bf807720ed15fe0168aeb1a1a295c0fd8ce1027643040208d0b0f7214ec29e83990afe107c6878d130a46115a52bc3a107620e9452b8d0e95db01fc06380a095d7327c06e825283f7327c0fd80dd25e9280e0a790ca85b70f1427041fb993e4bd45768cd303f62bcc57580a90e52196c33380d5019e314c6308a0300fa02840b982db191d2bce0fd8cc515da334c0c3825918c1280e29c853f0446089c5018cb895db15f464f40a99a1a032c06280c919a6318462980a919d907ee0fd907695d72bac1628d070cb616f437f832f02b92bae3a193f119012a1e01f81e90e3529ce2bd8d1494af15fc6854a538cce194c54082b714a528b63138d1692b70924a1040a9810e02a24abc309116524f601a853f0a7a023c07680288ac31584650475d8a7214f4891457d829e40b22b0cc950ac232b22bac2a12721136e0b1816720bd0dc632d86670a7214ec1e494310c9201cc0fe910b09bd0bae33e819e82bb057412982eb195d0c86103864884a74bd49ca415d82ba3f6c2de85390b6a14ec29f807100de072c2cb8253064218c406c846501ba0dc426d8a7e86e314e429e807106e214fc7ed806f039614ec5908b41127a15d4625809f0eed15d62a28b34864301c429d853900de165c2da85bd01be18b406d82eb82ba4e9c64e425380e214ec29c806f0b2e05742de85b505d6037c129862c85d701c429d853900de165c2de85b50c62037465642539a661b5c680415d82ba0bac1298321041225949618a730b7a16d40d543218b7a16d419082052c5d) (ReplayFast.packedGroup 6 0x2564471876a8f3f0bcc006897f05ce19ec8a5884f10921fe47f886ab283e1a4446a806d12611dae00682f312f225fc954896a8d6b00dc01c8bca8c2f09a498d429384ee0a4ca0f42f385e6185c97946858dbe17bc18f46178e020bca308c105099637e2179c2f3001a019c032819b0c222274894826b1cde1b5c73a42f3801a0bcc459831d13190bce006828f00ce01940cd861100d225e417982e71cf21b5c73d4611801a019c032806912f2184445982f305ce066c73e4611801a491444e806700ca00cc01b9129033625b22e5c0b52631137626e88d486131784301862e846305cc72041d984ee2f6a006c32f03b200343468012801b0764197800d0027223c008c8630e2e3f8a006c01312e61a4c2f089b90d7608c419781d9041a088c2fe800d0022254c4b088ad0bae14ec300898d0632231c110951717d508c60ec8223225209ac197820d0bfa004c35a80371bb608c434989730d7626e42f0895312c2175c30881b30a7618043b588c71d663ad41e683030b9d08c60ec8ddb0026223c42f877129ca25cc4dc895283b3004c0ec82310bc2263418486172a9e4fb413482190b95185e0ec898d110a225c346888f10ba1fe47d38ebd11150c260ec898d0612221444b855984ee0fc63468bda861307642ac954e846322644b9954f0bca09a49f6898d043222c488b88ce83b3004c118889912e617940098033006e1a340ec88cf04320c5c12788b1065e223c13482e721e5076634685fd00260cc41098bdb1a8609d413b81d9116108c6033806500d608c4184831b07e21b5c0cd84e10c2e1a145ba88a28d0b019c032819b006a09dc5ed868d10fa2f3448a461780d2019c17980350072231c44f8b6b116d0fc618d83f104d215642e5c8c7113e1a34173832f21e64b3a2acc2690ab1156e27981708ab3084c2fe833120210fc62f089b90bfa00cc01b824f224e082c2bc83f106621bb4403855911562194456868d106a22a45e488a11145156601a827717b61a3443e85592726374a2acc10512290fc600988c71396227c346867105ce24943554309912e0cbc11888850d1a0b9c29042318bfa0c7418c832f110e084c6a1827d03b31fdc184405b8d2a23e2009c5cb0bb220cc01b80390f3e004c30b805b0bbe156460288a3122a222c2ad857912263efc34685fd03b246fa02dc79f1066222c0098833121a08342fe85cb0d6a019c032806900d6452c3428851101a016c04f83f11f72219a02dd14b10a21dc42e5820d0bb220cc11881b31145004e3cf85cb07de003c3d186c31681003e02d800f001a004c45e47a384fe0c2417285cb0f46224443b8859013e18e493147a3865e09fc18482e510662c7c135888a8f3f00d401b879f016a1e8c18b8fd88f471e7c01c92050b9617643d188bf0bfa0cbc33b91bf0d1a231a3d1c5cb0bb216ae19785aa8f3f172c2ec8833065e185c95988330c2e17f419785cb0bb21e7a30bc67b1145172e4198617120a2364445832f111200dc01c87a30ba6228c33d890d0ab2301448a857912261a342e547a3914619ec5e980330072580c34988f11226536c3d1853b0c0222dca768908920b185c41980370072222497d888b131a0c5c48285d312192416486914d116d16ae10985aa8c2f20cc30b80b511b22f74486867704d60cbc4a18b1f116e0b9413f83088c2f176c41988a30bfa083433d832f0c2e1e7e8df88b70d2a1e7c48248f98a2a1baa471c5df180920ce471883310ae231a419c68d1065238e0198039065e491c4288849101a3e7c96790870d1a258460c869511f224acb0192512b16238c2bc906112a5306682d879f12553046198882c980b00dc01c95a69113178c2f28888914341844504bf785ca2c7a5eec037007217a42ad4bcd820a37425e5c5df0ab12f262f6803300720f8427f841a974f0f4c8d64ba3807a46425cecb9920a23eaa5cdcfb71f9a23b25ccc51711d92e5e2ef855a971f17648be4b859b6e139a5bac03500722dd25becdd12b6238d25bace932b0a37424abc8b304fa255a36cc2750db12dae1738f1896cf0df481f4b41864a26324e5c8bf1372233a26ec979123a019c01a806900d622cc17989cb05ce1e7c49884dd1bc11dae298881f0ed6459259fc67d23112cce35180b504fa0e324ddc3611f7126e634195b8931b02d413e91768db309dc4ab40bd876e5562049c0bd0042007c04880932046567c1cc42a7a51202d4153465780e601dc08b8111016a54122b9c6bb0d820c8a216c96913c1067e4dc935d13861b644d88573136a10b428889b71f92067c285842d0db226c44dc935d138614444db8573136a19547e286570c9e39440c4818d167d10b64dc935d138626fc2b989b50db226c405a8997085a27040cf89b31f9226dc23682e70c6d10b636c89b126ba19b436189bb10b626343888579230610b44d749bba6ba270c4df868d04cd26369ae89c3137e1a3405a89970cda21743fc93308ae726fc9ae857313851b6636c89be915f08dc8f346d98db226e49ae89c30a2e02d44cb868d11da21743fc8fa68db326fc75e89b28ae71a3405a899705ce26cc4928e44833f1b640cf89bf13663af43688683137602d43278f870af6149430091250ae60af44578ecd0a8a3d8a36cc19f0db21b444df89b30d0626ec336864f1372135c85a89c30d1a2ccc2bd852524a218044c689b1066a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ba086c6a10c1256841ca83910052241411b838b04be0434a57952f0af21e12086cb6107a611242308079021a2ae4a0f82770cea0b9c3ca879303560a4c3e0878118021e142a18d1d07e90436178831d021a0ada12fc6a10ef209a40ae82370c2e0e541c8838b0c12097c0ee8d2f0c5218746058033213653ac80a8ab9222e2c4212fc6a10ef2185c0ae839507221824ad084e304be15a401480bb0886118431182730436250c2e745698d421de40ae82370c2e2d84304812b127e09cc2f290150ad22c424a1c6bb21fd24fe05c893e8ef3081c0fc91248ad308dc4a142eb85d6300212fc26902ba08dc30b8b610d421824313862b0c42449422181d301660a8c80a8b1104260cac12f877920e23f042b44617846e2d8435086092b42173430b912503ba22a44a18b1102c641724a1c9f72af62eea49fc0db04e20644532815702c62244588478596c230041758c0a8c2f08dc5b0858d1802302c2bc82ea8ad33eec4fb4395846e182478785790b1a302c60081a116c20bae1758bba846f1a8430495a1210a0e5409881dd0de622c425c41ab8ff21e0489981ad20aa302c2bc858d2add013e1ee845b1ca202ec0598605087a0bdc2f1893502ba0e441c586a1120a06ac5329015162215a460686bb292e085c014812b046e15bc2c882e305be01e4172815305e2013c55c86170c6508de35d949708b60f742f186050c5a18c48fb8243046e51c41b996028ad30cac3c281d30ade18c4134825f0ef21c442b4914b2c2e2ae23c2c6c30d4224d489287030b1a16443198c0100f209a458f8125165506ae22d8e510c0a088c3c290d7035616341518d2e8f0b088c72880bb126a18141ee845b087a0e4448286a107160bdc0ae86bb292e1e145888221065607748928c0b0b1a1644600807929ce24ee0928ab905e20b7a3c2c60507ba116c21e83911ca202ec17b821d0052058c14683330d4204ac3c282dc8357177c0d549318d6e5862495c3df06ad244619694c090f3257c43c8911006200b475e806490f321e4015802d251924763258300922b059c014421f8c7a1b22006c00d043d136e00684da9227003456547c7801a1f1a487c00d127513e600684f891a300344684159801a0562486c00d24592426006906a920b00344a548ff801a3fca47cc00d22e523d600695c291e30034a8a48eb801a54ca471c00d26ed0a0e006828291b3003488048d5801a526a467c00d26e9231e0068ffa917f00346d448bd801a29c245bc00d245122ce00692a6916300348b448ad801a45aa412c00d104922ae0068f969153003484448a3801a419a450c00d1f29227e0068ffe805300340144079801a01e2411c5fd104522761358a3891330c1419145a78b42169c4b886c68caf17ec34a85130dd63f3457f41c5801a0f14870411b826e046a0e1c077080e50940e1837680e7195c03980770222045c01281c506e5000e1d880028e131adc384400583d600120b6c02f02d9225e2488b3090471a54411489186562f5a445c679121d067601f819c9113198c0e648318a7e20c217ec5fd05f90bde1ee82f6910f19f479448858baa58b243fc5d517b121f6340927490ef1754a91486787462c82184c7010611219623b923a909b0a24af14833816a482215ac0b505690aee05a82ba856f02d415b480d816a53da0cec19d2a311fde2f18ba08f473af4ab2479f816a48f23b5c67b29a513ee2dc84fa8db3177c47a46878d0e552a1b1c03106c51ad600683c9040e442233bc2ab2c7d17de2b7916e8ba302d4a094007826a038c24d800727a1000e29180028ad31c447e082770bee487a1afc69506bd153e340927e89d70fcc74944dda0024c9c830448f864a0c9c18382b9816a0ae2243c00d1296424222ec00d152900161139417000a06da003c7350f5e02dc003837e853719ac14d92bd0a9e50c4300845c879f00ac064871c85e70534b1942a785c248fc16e424b8cde19ec84041cd829a0a9a035c021004a05c2034c5f10436029c127406782720472032c48f0c7a121a01cc79721be41cc42a84eb0b3e1b2a01bc5ef049609440d281cc806b01b4ad6847e80670e5ca17839b0ad2110a001c13d092e000c3f1882a801f00340229118801b4d7426e800d006e0fbc019889d04d600d4007895880670bcc01b85d9001a00cc46a832b02ba13740338065007201a4035920521ee19dc43f917b02b624fc59989791262174448e4037801a00cc46a832b05e6084c26e80b500ce0194034806b11d62f7487b85d30cee494c36c82e52c4100d6006803311aa0cac17984dd051e2fdc4ab403385e61acc26e80b5001a019c0328035006600dc01c806900d63f6418b936f113a176c10683cf127e1ad44758bdd21ee14c433b86c710a22afcb0188fe8d6b137405a8035006e3f64006936f10fe0bcc18b889d2b921dc4428925c879f0bcc26e80b5006a00dc7ec8317001a4dbc44e85db10fe0f3c47595c90ee2214436543cf879e00cc01c9602879f00349b782f311fe05ac1e788eb269a253448e89310a2647ba1e7c00d26de17fc26e80b5006a00dc7ec8317113a083413582f30bb621fc89486b30066572404f83cf10990bce179800d26ba25fa26ec4dd001a4d7445944dd85e60034033806500d201ac9ae897f0ed615e435a90f7229621247f8941f09b91dae179800d12fe25e4173867b0f3e) (ReplayFast.packedGroup 6 0x359207dc65f01f5301e1229520980b37d46b781731ca52fde33482de81330f8c04c4bdfa12e0c925eec5b50b8a104a54ac5b50b8a106a159c2b3056d25e6186828d15290ace4bc82b297b309f415b4bd7842e23425e9c217114129a614082b8840f081c53445cb8b963fe2549c5b921a51ac62d98a9282db0a440b646af8d5e18e43584bcd84fa0ae234ec3390d392f2e0168031005635125bacb751b8204dc6e54bc9805a00bc0158d4083df07bc0f681f51da11a7634e82a69753182c97c4ba1807a00fc01d8d8083df3ae40f78f2297371d7c0dc4b85808e07e403c4b77819235425bac13b026a382a534c04314d12dae05f8b31008601e25a0c04700f12cc659880c9018a34f2598cd4d0182362a595c1cb05712c8602180cd00f12c7e0ff820505711e1e1df80d90f0d0a1611382848f0f50e43c343a980820ea258ec5e32c55287e28a850d1401272e50f89ca959720ac93b92cc928f51ac4a346598cc619640a1815109652b1e2da85c5082d1cde21194270e6e219a222c0c90e1e1c7c397872b05aa112c051438589324b6c2228384957f2a3c1988ab8952b485c014463788da18da428c46d0c4512d634f84b49017352c6e640078856001a359cd5f07e63cca344c3a50842001a323cf7d1af20fcc7b3463d9236109c2108dae846308c46ab463b8a2227aa2d1c5a30d1117fe2ed820d0d660f5c2ff863b10161fbc42891070c7a465a31dc6470c764d62239c17108e600a2542c4f917311a06340926488bb02d429d86a125950a760a780dd08b908ee05a829c801b010c00641c9847606940e4478f81ce0ec42b08ebd0f1d091e11a8247087129fe21194270e6e0e0253ec0d9077e511a1e1c1a30ad6011c1e18551203e090c451943286bf09dc33d835e94f702d48ff425f88da19cc12f44ed8ace13b253cc023003a0882516c6e914e228b45334a7393da146c4fc4a7194e2144428a8a5a94e329b42868a6494df2c442868b1a94d3034403c4a5f869205c2528cd771cba05cc6ff4a45808a011c1704199a6f606640c980cf00f11db602381fd00f102f605e876d06ed28be8ae8502945b146c52e4a1f943e144428a8ab0943f2aec28d8ab293972b1c55e850d157126e633e86811591263e28d851d13a1263679b8deb09063d02142c545050925fe1138d5e92db056c286846f1709258688a896092d750e4a1d817092c329cc1578c14923b3f04838815b269e139c2d7891c912702d413f831929110bfe2cf863d09c90a1617f8a2f06660a1227cc8610e2a3f9217fca6f26ba29fc53d868d050a223c42d8fc114a222ec50f80b50652224c4c7896105fe29a48fa815709f2297a142ca7b14de0a14517935d14fe0cb44b58a5f12fe1e747cf896c92ff0a14517935d14fe0cb419f82e505ce4c2450f496ba6ba29fc1428a2f065a25aa142c97f14f619bc33a8a7d143e0c64142497f94f64d7453f897f14fa224c0368a5f08e2238c534497f850a0c6450f82e726ba29fc4b8c68d0a430cbc2904285a6ba29fc3468285061a0c3c197888f10c61c5c4068a1f05ce0cfa4b6d35d14fe25b4843897114d229e428b8129148925e614081ca92e7135c78142ff84260cc417f49718fce29ea4b7c27705f525b62c8832d00da28ba425c52b10961b2a4b5d1f514a12586236832d02b6188c537495f9f4e47ec934428d851a058c18749418ce625024acd5830ffd255e23683d306c249ac5858953101e148c3e183f492a70d848c3926a929b1f4c930494b8bb24c748c549458bea24424a1c0db047e4cf249fc0d9047624eea16946c8fc700f4a5c83a7231d1e3e09c84d50fc6019a3c2cfa10b211e0628b8b9a8ef30c4c9808667051a2432094c4750251168e2d285a316391d562dc85c1080650b4a26462385d614448e2461d85d6144499b4617820a05d22c8c51105d61bbc856907324b515a613e82b488c307fc15a4395877210d4a4c42eb8a2221849244039a6ba00e2027d1df1c6900e6019850d0a22301c0368525009e310c01c815b1425097e265957e809f14440198c410a1a301c2878ba9026201b4292804f0d760cac351815d0bc2097c335846917be19cc2658a1302b655acabd87550f9e2ddc0bb848508b60f7404d923883ef07dcaca425f8d4625bc0ae866904fa0a2414384b9159a24341c7955d120a086c542404f8cda02d45668bdf18820b9c4a29494806700cc288850f222a013c5d6806d15ea0cac12f8a4913b6056c95c87971fe21d643ce8175067e03f417282e7154a09f43c7425f93b6087e0ad8890821b1aec30085e10b9d013e0368af5175e013c01cd2b921be00e442a821e809f056c4ed40338a22143c2868237009e00ca056c349120900ce11b83950c2e138c12f810d14ca09ac0568cd700663c2a056c23714ca09ac3048293015a33440198eec815b28b4056429388c24ea2056ca6516c202c46ab809f13ed00ce0ae823714ca09ac0d5838b0d421824ad087030bc200cc318843508c201e40998125015a0bac36b8d991c320a4c6a942eb9b3a386c6aa8293823e076e7ea82d4815b50b4056403383560e441c586a10c1256842bc856f0b1a18940198c01017202ec8978079120a24ea086c23704be2d8430485e5181604343178b090af20baa086c15d046e179430b8609202a2c4460581ab0e061aec2e78217043604320d5c1db0b22)) (q (ReplayFast.packedGroup 6 0x2f4442f877112d2167214cc1ad0531166619988e28457352c52e4215842a09542cc822b064e1b2c5fc9111216635f2365c50104551666193933a89db05ac4808908842b085427685e504aa0864360859917f2304c2fe95a922711666416859917ce1fac7ce45998d2a35e442486cb242a16645b1482d92c2272c809867b105a4a0210ac4ed04aa086410a8bf918261a54133c5fd1215085654e88491f3e42c410a8d7917ce2d5c1338643221d08564e58a1f0cf64a04321869520ba08545f34bd18bfa2f4482b4a9da4ba485454e4d7f82d64fec8024d7d9af221244099179182535e634a8d6b9f3e099a238c9610a0a586a115ca7514ce29742388a1c833b06741154cbb9ffa223a649c31920d12fee18c933a85c74f3c1714bd18652238a238c67b08e1238e0b5937b11c52db67a18e23092e3d2a485c51b21762db2276d5e904ab35ac502825512d22ecc5de8bd109d923860e9934a84ab2814649825509fe040c4b48bfb065a2384b0d8a4f170608442fd914091c325a496e8cba84ab35e412a8969149e16742fe88e08b3b2d24ae48a4e84ab324c7ed86950b3a25a448582551692084c967907910b62e0c7e08c9f2572086c0ab8c8e9af325a45d94d71863a466a6b7c5e31ca2577c0d04d6b92d22bea5e7c969179d202e47f8a8287170e2c78743ff8f9617941228a7307fe1a72200c323101502c605890070816104420085e3011a104a6acc2a703be40ec13e82e297f71a345fd4bf587fa31f2416c6950d262fd2214c331085220b26a6cb7d0dae202a6a5d5c916ad12de5f38695096d303e42d87eb0e22303a5b1d0bb15751e6618d8798896f2d8c53384b704cd303e8a58c0e832b065416281909a8b0c8c192828103760ae26a0c6650cb61b3a69fcea70dae3a1a69ec9611e9522fe1f09408815b543c05646cf8cce22fc3674d3b92c2321a12dc25b04ba3b5a696c9611e8917262e484429a4b3ba419d8f109a3f35646ef81731c8534765bf84cb17212b1e0008359158d34665c384c316fd34566768d149a2f2c042618af69a2b2d142658b5c9a27344c26584bd1569344e55384c3155933ce6798ea48b2b16542c980789a230efc8ec4d0f877e5292686d507057917062dc85c10c61342e8dc901d281134262f086e49a0f1ac4a574cf78b76170c3184cf39d5a148c74f4ced898612f45a74c8f8d7e0f9c5e98c8e99cf0a0c15b4bd197662f4428d8bbc96db2e9c5b64bfb8d222fea670c4cb097a27ca66cccd913c9337e2658cd989862772205c0d9081652f266bce731b1a0964734497f9d7e25fc773440ba3ce102a635cc6b14dd334e2f695ec99a32abc25e8ab8999702d49654cc997ca12f46064cc5ac4e4e220d4c179044206a415a4cbf8ce21aaa2d6c5ad01124fd265ecaab1bb6293a65dc1d915552eae84f944f175532e655c8ac9154a2a7c58a8aae8f03132c3c04cb386b62eec26184bd17c52f5e35f83e717ae323a656cea11d4e148c74e4cab88ca118c03c4ca380ea5692650c2170051327e35f90b6992f06ec1564c958e063e2a649c103014a281412a8afb0b562f3a63ec61318f9323e2f2908a99174edc934469d8b72170431940afa84202bca5e808d088516de28b91f3173110762db841d2abd181e98981310c0e1a721ffc23d271a0ffc2e74c8991520a4a643ce611af605cc7014c859bde393c0b98d66990717e462044198832184c2e745a38a22168a43ac68d065a09dc43a8fa68b4711b42d14c8182a6432a63ec61f0b9d31ee7ac833b1e4d31e6302844698ef39d40638d4e965f2cbc7d885a518eb216c8564b13a1be521a425c46d162509be137832484e30cac3b5426f84de09c403c40ad815a0b72364c5d90896212a17fc6cb05fe1b22638c197060a0642326c5e30c9931b6195957c98c30e3c0d04c5988964a3a62bc91d065a216c2c844299f8610a2320c5fb0bba08449ff904721be19048ba4c53865e0cac4e145b38b8216cc626c5050831312e35184b90cd2062c0c84c499dbe095c12d8d9696530e945944a7f874a29fa118c2311bb930f661e850a8b6f16dc2e484169887040c0528b4882db371470f8e251c2a385c1d5816c987b4d342824c39920a0b72489c187122530de35b95e48ab7025c2ad42938c0a0a4a019d35d0065162e0f1858a8a030cbc2804c33826a4c0a48fc0d5123d0a662f082988eab17243aa410d8a760432503c1e3296922261ef8a06834318140d048658cba22221f2c3e510c930c60169206985f35ec1138ed494e750b45394431a84208f42184b6fa5c2064253bd437235d076e6c78dd11c22353c0ed882a94132bac717447f8d760c6c23f49f98b8a16f4221447f88fe05c2183c6c1060e136c33549d593aa27e44ed851113a527e628785171401275650489d50a3a27e2539cc19200d29c65168a7114ed263e6c782591cd5146628c898f13a6147c4f5451993ee280428c89da943f2dbc5b1851b16ad18ee31d8a09143e27da31dca73143e18ea275c4eb1a9d0fa61f4947c985b35f469f81731b0d309e00f81a71f21247e9da92fe9237309c7b5463d8c7a247c48d4249864a0c8c12482b88dfb03140658da08d0b1a1419146fb8df61bf432f9256985707b40f38eb0984f10ac6d84c1f9cbe38040b98d78983b39dc6c882591cd911fe7ed92d2869f0d3c23f4c198be208f42e74c1582e6) (ReplayFast.packedGroup 6 0x93401a89a304aa2ac455a85fd1a264c2a12ac9cb0d2a344c2948d6b0ff5093601a825505fa0cbc2148a8f114e2a6c10985fd049a1bb450d87fb1fb63f945508c9f0436323c0ab89370d1a2ad2214c32f0d2a145437788610e2a47d48e88aac84ab00d412a82fd93962a3417e4255806a095428b8515291a2a84304831e84ab13fc12a8a8f156a3f7c0ab958d154e53cc5504255865e130201ac61104aa00d421485110a2a25c45f644298c22095401a8429066653843c244298c22095401a833329c21e7201ac5e10d76056401a8333162500d635d85e102b200d421485fb085a112c197928e885b25c45ae415987ce4d1c30288e3170619940ac85ce885325c45c840358d2a25344528035170e13e45a74035a68e246401a42558c22095428a851f065a15645ae8bd30bfa084c32186390d161a4c3768c03182e1f3c9188105091a0d845fe42558c2209545488695114a17f45d342558c2210a454e8c17020a095418f842d1d0d09561f38b831fb6327c5eb8217043622849e08254953b25c454e44f989f2416a54ecb5d161a2e44502c32d0bf63162308c611160e2a7428885151346281254ecb070c22268c54e8785940a25c4530832f0f0a290a4b8c2e712e12a7630889a3160e1e764a6879d153a29323cec69508de239c3ce87fb23a2290c52a4b078df2184661885150a2218445834c3188521844548cb0718ae147e586851f1861184627f84d717ce305c5488611065a2c32618c2e70a41305e57b94ff03b110a64a68695085214841738b00806b233c23d847d00692a4627f810517ce2a425b3ca97155e33444e5961115792296593920b23a11a5e34b8b66898313fc28a86950dde47d442d886110c61d5c38a87170a5614a41a0833f0892032c26081f119a6026c0bb817b114a30c2608c50d02b624749cf87fd0fe614ac3ad844902ee026caa44a919ba20d746f74a8d8d2a30445488a8d08de12f4609c8e7206d3046948832d23ea2aa2607ca6f129a2c125fccff1283d25362a784bd1299296e52d809f16a92fa60b98e5a97cf4f0408a847d1fa12ece25e8d189627238c4b0479786622c4cabe454791c60aba22cc54704ee0844180879721be1d6442a817708b2027c5af454795ae2c3c04f8546957f2dec611894b18892aee04f89459ae64d946af460992023f6c27f8bd686070c0c55d89450c122a3c42b8aa68c13485442788490ff23fc4304868d0d5243540ec8d168c133044586430388b625ec05d84d7120214545d98d131a52327c6478609060608f47a044db88b6240430282192106136c5638245258d0bf64e58ab1151e2afc0ad82fd0c452f4e0ec8b0c960f2c1c2ac8bec97a3560c5644ba78d2a076458b8ba715c12f3e89c8bc4957717c435f83dd156e24bc58781d922b218248098abb17a52ece34a85150bfa1bac42d871110ba1f4c0ec854f242a2c0a467c16b119d2e7e42787d30a9e2f1a51dca3b14d92e3e0358a4502e204ac61c4b838086012463c4abb817651fa304c5f102d205941f386bf0c12404c10b88d111fe13c41c88473080a10f2559c849216241740ab939e953b376c5e14413a372104c1f1901d00e2401a53acc7b1e19299e84c862c94bb05acac64a4f865e4b3c8199120815f1814a108e51015d28ee04f8b68943f35fc1938908943b1a5c3488c40940b2fb45588ddb14b52516337867b1569242e0ab95be88b311647df8a388c2f086482e815717722fa43f9875b0c2d24260b5890891ef19ec94048ed95622fb433d963c91d30074a86482d8fae210472246c780d64cca328c51d17d241cc43088ec8b93084c98f459d8c0a1f2ca2085c88b1f23fc45040bdaa3a02f21c5c58f0715147e34686951619131e263852489db23b425bd05124e112763498944869b55349028021004e0d34450442da78e37aa19ec66f2c790c0eb0190210341099e8bf815b04ce167c2744215a6ba0852133c6c7109242c40ad84e909ce16bc3258650842b085421642559bd61b5c7014215842a2812115c67b171d085612a821504ce08ac18c896917662ef42fe90b3227108ae133822b042a0cf412a8303093a12dc009c32f0025127619e91e9085e54dc1948157031a1bbc728885b20e2303c5fc8c13093a2e7a25bca7514ce17f485d430384ce08ac10a833d04aa2584728882d23d20634a9b42678456085405a825504ce0c64493426784aa08540b5953704560cf418182670dd6216c38884b714ea491c52742678bf6099a25bc89b179d0c0e133851f11d1099e0b583e109fa199447183290d82099c18188cf09da23da133d00f292e17cc5cf8c17170508ae10a833d04aa16741338c93045628b450f8cbb2b91099e12a82150b3a0cf428386cb105a12dc13388e997f2226c52e482da222226c51646cba3d254dc18b81811d09167619e816b2a6e167219ec68d0205085612a82150d961be44168a9d147623a40818969067a376c555433d94ba287434a832f111e217443187f90e2e0b9c4de833d0af209a432648e98bfa23a44858ab31af21e74521c32f1fc523a652e88e9148528ee55d890b14cd20b60b584ff0b06040c4b48cbc8d971b2c4168a3a96c735ec6bb86d71ac528ee54e822b896e17f419790ad10be216c431877120e21c5c115846f221e3f8c51d4a9d939628b4485cddb020520b612a86f904291b2e2cc82548b3b))) (q (q (ReplayFast.packedGroup 6 0x252c55e822b152e57c4aaa422b806a0854032810515a22ae41158255954a144c119422b806a0854032810515722b441158233a3de2aba115c8b5143e272a0bbcaa50a261b22082c065020a00d410a823317e2303490a82550cf6099c5888849216205dc5ca890b1b5505de0328105006a08541198bf1181a485412a867b04ce2c441158b6110a61c5429584490eb20d0c193817684573034485822a84ab00d40328105181a48544248ff104aa019401a821504660abc138834308e109c6032810516c200d41198bf1181a485442490b12b7e055ca968bba820b00d410a8065046604142868c25173e4852082c035042a01941198105242a214c38a91d1157e00d410a8233020a485442987150a5611243ac827102ee00d410a8065046604144a68271064e08645e38ab3242909c601a821500ca08cc14a850d14de09c46124295806a0c8c11982950a0e3d1214ac035042a01941198323129a0c0c2f18505181e30445e3423380ca08cc49a88f5006a01941198c0d242a21247f88255a83e2c42119c599042a08cc90a884f0fa6153c4248ff100ca507c582423380ca00d410a81050a262ebc4c086bf02ba2f941c98cc90a9e1f643ad817502ae2a0c32a865d2b1e23d41918dcd25de379a082c065006a08544a68be480cb08cc0328035042a04144e58ab715621fac38c4233842a019412a810580ca00d410a81050a2a2adc55388570b322a3a082c0351dca00d419187031e95019601a8065064e0414119829486bf144428a8a5a846700d403283272676041401a8065042a08cc90a88491fe20d7c28b8515085255540ab845914520cb4934435f806a0854032810504664854429875910923fc47cf867b17aa0f3456b8a290d923e641af81572aa90f3601a821500ca0c9c0828233242a214c38a852b089221247cf86950dd617cc1e69555095a05fc74343cd806a0854032810504661a5490a88491f3e416c42787f9164e3fc45ea8af0846708cc28a915714c655540ab8458846708cc5af8b0f14c60cb422c864102ae55545c942338d2a25340ec8b02820b019401a82150466144428a810514e214045f74105806a0854119851500ca0c9c08288e312120ca444690a7125d041610a82330a2a145c03283cd242a213c42488530fa63fc43ac8429020a2bdc3628a4a820b04140ba817b02ae026c5418469187e1a02214cae90d8a28fa1e6c233006a085428a8b0f0ab230220bbd09d2086055c2dd85cd02ee026c62643038a0a34b2119c0350e0600d403283271e95019601a821504660194288851511da2fba032c23300ca00d42838c9480cb08cc032803506060d0c4b043038466019401a821506860c0c10c905d02ae0f3490a884921623e7c4018afd17190f365f7861717250c0e4a683028687136c381915286071a5410c905d11ee055c2fe8bce846757a4032c0350646019411982958a0e46aa119c03506461c0c0328d3d1a0634147459151292e454c0cd92f5046605248a44065852a00d410a870300ca42f42bc8302852b00d419182150a160a541f39555170616b45eb42958a160c8c14a83431d0a0414ada42958a2a253414a905b10b61c4490a84f916a10d7e5c98ae9242a0cb442485a71fe225ba1a1cb7f15ee2ee428b85fb04ee0cb433d920118e90a56573835f1711019601a8323042a3a2c9e38ded020a3d2c28b851516fd00d610a86bb006a0574032829515720d0c55e89cb159e47443ff87fd0fa61f7c83892d12316206cb0f8379153e0f34552845b292e110410c94212c062abc9578ec6852b00d42148c0b05ce12346058675177632cc08295bd0529123601a842900ca178435d89a302b22d845ca86f914ca57ac3b98fe888530d0c032803519661be4214850d0a5225343ff8be30ff23ea2214cc2314da0b9c3488b2704d6546a1a1c065006a178435d816b02b20d0c84e86d709ae32cc19985471f090d0e032816b006a160c1a18428885b017454344299966135c72b8ea124f64f1c6b9835b82e637e21a1c9a300c90bf6aa0902c80cb00d417e806516cd0bf601a8065152e0bf454f8acf157222d40ae85e10d762abc1a183e70c0a173c1ad876f0f26572495c8a2302ae085c10d88a086b711ac34887d32b064654564434395722abc2358691153e2a9465c895915fd019617e803506862c445b08c0b05ce32cc5dd810510fa1e0c38a87590fae14bc0bd83f300c90d0e01a8cb306862c1459b854f05ce20b21a1d2af06862f8c17386910d5a47eca0f43438a9e2fe43e742fd806a0bf45b3803506b600d417e834309861a447d388a5107229bc7e0941e86872cdc611842904ee25b217ec03509fe0bf455c8acf291a130c18f8609154a144c56f42fd89fe00d41a182fd06b72c449728c0a868704141ad84d717ce37e217ec15d09fe523418f860907c21aec17e842905ce130c3488b27107e210442188170e2a1c5c1a1842d0c02306466984490a5a144c5c5442d8656095c2638af488530cac59b42fd85fa1a445f142fd97c60b9cb048b26849b135c74140358bc21aec01a824d05fa10a44e5842d114e2ac454d83d30bfa0cbc856928f05d6217c22590730ee22a8427495c902ae286c18d82190ef110b601a82fd049a10a44e586f9065e1a54377886110c61c5438b91d1068209ac51044298bc21aec0ac842915362ad45428aa085fb) (ReplayFast.packedGroup 6 0xa1c1448dbf25da455425c8c89033201ac5c78097012a0e64086832304c9022e0568721006a0c0c056808b030e06040368253063e57fc2f286a3026212c4259866922160af4303830b28fa0fa410d809900ca170215ec1a72bdd094e01a8303015a04c401981538e061784138408b81aa4bd406a818700da1a8c098808b063e0c8c11e9155096610b46df92ed0cd2442c0a9801f011a04340ef415389621a8c45980ab1ca224e2045c0d50d4604c496f8dbf04a6066c25885f309661964334910b095a007c046808b0616077c63e86012c8502b601a806d026202b415e950f03260d2403584f9090e054ca9c437387262df2115c22b1d0902b601a806d0d4604c415e819300d602b215ec03500da1a8c01982bd0ae60c7c19185e50da608ac1c98b7d1cea59140c6847f039202541278d0d131d08ae0368323063e3f6c2b986a3047a08ac05c808908fd02e609884c10322525c05c859c861715bc56142bd80663a12115c5e10d7608aa138c6e72bfe17ca132cd251e5908ae30980d912750456309840a806700d4019811502621a8c036850b0d761b5c368850308ea05940b494e3207a211c41886cf2c8223c490895ff1ab206341668428839314ec3008638822b00d408a86bf08ea3ebc2e283eb07da1a8c61e88470da2243a08bc475096212cc34f883c822b00cc28140379b7e4bb406a86490f9500ce0198625022a2b1c01b860d0bc60c0c01a81170e0504b601a85e3158e045e35d91b10da218e208ac03700660c0c01a860d0bc61a8c03687030d7646c4368955f022a3f6ca404115881a178c038806f00ba192420881170d3e0c2caaf4037806a04c401b92ed006a00cca32936d022a1a8c25884d50ade061c7289630822b4db401a86a325460b7a01bc0330c4a00dc5638035187a1aec3688c291a9900de0198035006e1034201860d0bc630f435d86d10d46011c56d85cf285a563c0d3884d158622c4014856f125500de01a8131006e1b4435d8403006618342f180350d4604542e7942d2b1e21340c884c10086508410b8608822f07245cb8596822b4eec60d4037987a00d2019c303006a04b408a8033030200dc08b846529464bd4296411782fa170467b8265021a1c0a01bd2df29c6045a019c11525da36fc096864d006a4d3408b82bd08ca10141fe94a311b206d497a93af187a1aec63e8035060630f436b8dbf234a00dc68f822b034e077c1388033079a0b9c0814033806609ac5268a4114da53cc53542bd8bc618c430b860103be009c0d18c3d20aa0dca08bcdbf0bc6035420486310c0214140ef86d70919045601a8303025a045408b85e30e061aec8d886d70da20af430986a300da13a2185c30b11590af68d885c119ee185c683810d27164154036806b2c8a567c1b941178bc6102467b86310c021c0c20691b10dae469415e943d00de077c0369644822b045c01a81151f7a353461e4115822e04b401a81151879118e32685e3080a51e48174115808e1aec3688d4d25120454012801d08f24ebc4874117806a04c42048116825b00d4098812c88033534200412d806a551c326852b08c604b4a5185b2825b14ac01a95470c9a04b423186130bc60c0c01a87030d7646c436886a300da58c4aaf92112342486a096c52b08c6102401a95470c9a0c0c3818d4d022a4a24012812c8a5700d4aa3864d0a5616fc132c64d0c2e40bc258815104c916fe97692df0b671a8cb18452b806a551c08b864d0a56185c81784b1286e4684560818d189514ae01a81170bc618c42d991b10da201b42de85bf0a5516ce1818702822f178c318864d006a4d340c892f9022e35342d94117822a23a408b42658bc618c430b86012c660992153c6a3054d0c9e74183271d0d190625884b30d3e0e6231cc6a300da557a30bc5e30b82105a308ce830d4e39e2304c02911623d4a303c4b1009222ca07dc38f017610e410b80fa8be7193c32a84b284ab358412a8e488b5b136c01a412d825a57e22d3c4a7226911fe369847f063d160e48d8421084e36b227cd50f02621a8c27c452baace1a8c969451f8a56147c7bb83af1eb5153e704882b1b91151e1d883ab1d2114ae1d8852a81f722c445e80fb005113e61a484f88a5b1a8c26a452b87560ecc7b0451f875a0ed47ae44f9ac8a22cc096817089d33274aaf44db80da0c8a26ac1312546414a263ce471abe05cc6f344c1826255ca256d10b0cd6011c458848d8346309a14acfdb052911c6024806b0d760e64038841d011252047ed890e883b01ac1cc83b9205e10745918ac688b3085c45844299b12399c12c8e6e879b1d740814393822e0454944812286870ec426a43278a463a02181c0350c160ce4098832706062b02193c3390d32182c098869b00e201bcb18903b0c0d0c0e6df87210c0d0b0e26b8ea4852b08642f786b11526173a138ce4b1bd605cc6b1426781ae22bc208425582e637a2119ca5717b905de0bb8e4c8457375c6a981731c7905de60a8dec82bb04142248cad0dae3a1c2918e82820b3a7436b8e8080cb328ca544035a6ba00d410a8065020a2ae4568825502ee0414032822b152e00d410a8ad1116a057422d8605046625ec8078aaf0176082c33c832b0586429c0ab8c8f144508ce5688ab9139608ca0bbc035042a01940828ad115722a7c0bb8035042a01940828ad1153e49744248ff11572)) (q (ReplayFast.packedGroup 6 0xa16000853918a232dc1428d0085bb258469c42cd80020d642da853f04024892143c28719490af600083ab075a3482158c9130dfd0a9e28a851711e5042e241810a851315fc7ed83f6850f04fc64c42719a523484a148c6284cf040c0528a30802f005c02f811084cb17849a1426384fe550a129d0270ad20b84350894e848f3af468b42339aea2fa46fe41c984fa409c0e482e080ef037c19a807704e508ae599850283bb49dc61941c98d42565415c419782f229a41104195880a142a0c5cbb31a3905de6b9835b1cad05b630686192859054e36e908e82470b8c16e411f901249b207dc01f002a007410d890c81ef10249c640b98bc657b204cc6330c6a18042cb4097ac4622fa04ad017073102260be84b28067025c390803280d324544bc40358d1a114c3564033812e468411586bb00d202240688035012e04c425880490be600cc9e690cb0d4601b4a7181230966199407b831f0d0a08d41238503280a58c4451810c811300d404b8069032a022435d8131096201242f993cd1ff2432c351806d29c6054c09184b32c8a0254a9d85e50392199448696308113025c0ca80350262065c01988991d1501a601a86a3026212cc08f94e3006601b404480692276063427c4069806a025c35181310966538c2f9803300da02e407b86850a061b7418f8477096206440cb815702a6591404c832900d206b48a280fb19e6040c1e680a519162bea07dc40508661552044c03501f602240a9c1310d4601b4a71816c81f7054c01a81310d4613044268191096212cc39e80432842510433185f101f505b6b22860682a700d47de811f253103de5178e8481730c8c7454097806a02e404b81812bfe14b204bc035026202e46df92ed006601b404b816d01ee08dc15381872bfe17cc0a986851ca2140a0b6d46529c503de01980b9278e00d404b80f7085a4bb403686a3026257fc0bb85f3096214b4259831f0d0a061c3348503221651fc49c88b081ef04c46df921b25da01b435186bb25be17cc25884b32c62054c334831f0d0a1b7411e910b0eaa408a05cc03500da1a8c09880970d7600cc05c80f71d163aac18f86db1fb64b4c0b6847502d2211c418860882db00d435180b90066025c07b8eab00da1aec74586db063e3f6c96981710a06023c72840f7806a04c435180b9031600cc0368097092203dc7458eab063e1b6c7ed81dd246a538c81e838d286e5124af38e9f16ee2b0474a82231cfa3a2c5ba818d059a0ac40b6823f183905b6615894702d9077601a81310d4602e401980f71d5601b404b86bb1d161b6c18f8fdb25a6156c36e81710a06025404781dd0466128c0e4847084674844098806d2c8a312c0e481de83bb1a8c25884b3083a408c5fb40f78172022401a86a300da025c0198233171e03dc0ee4233a46a29dca7140f7812e02e4044803502621a8c019806d2c8a559c30380f708f2484488584b903be15c41dd8e8b286e3f6c35d83fe8317047c77584b2817300d4019806d0d4604c404b86bb0322010c12984c1031651047ed8393109a3aac1198409042e02e2129c033006a0e4c89d41dd80663a2c182831e83170c7c7454097806a136c0c5822b26e600d404b81dc846706440438608831716b411580331e2a3bb40ee8181031508ae01985ad1d1507760198035187a3d1a0c5c33b1e6104b60f3812c82a7457437086e30a0616e47d7412d826e2e8a056c0ad1dfd049e67983f71d55047e32a86630cba1994ac741178bfa098a06bcc491de23b6412e8da0815b3be46d08ef50e6e3902045c5bb225901ae30288950c6500ce019806b140600d4019806b026232043108615013200cc035808b0069026635185f329c612cc33186650c71022e10281310c42189c0ca8193252e432c9e6814b0d464b1481d8043096212ccb1886630cca03ea035c033006a022c0359373012f0604296406b811600cc3108615006a01ac09886a300da2a2c742857306465274369847f08ea53bc423890e80d700d4098806b011600cc31086270c561854181803509221c0c35d86d70da2025c9448b751cf2041474483b303ea1a8c5458099207a0e3409692d3293a13cc0249449050e50dc90885cf179618241a993d9032e2cc416682731742088c38d90c10ebe1d1c08f854f1c0e52dc706409786061c0c36b80330c4e18ac0ae8e890c22040a035c08b0066188430a8303295a1c0c35d8fdb00d5022e06b80350262045c01980db0d460e4c31393730be614b40c384b30cd2442c04591c9044611dc315830309224bb40cd81530266250ca3780ac811700cc01a81310606036c310862b0c2a066c32c870304e2025c045411781ae00d43518373006a40ac11540d7806600d406b92ed01b64dcc6df842d00f2049c08b84b10d4614b425981870cd209cc885850328fe394449c88b281af00cc3108615006a062c036840102622a2c260806b1f8a1aec282406b81ae01aa0c5c0350d460e4a056c51f179230b46028d6d03de00ec06290c10e3e1d1c395811f2846351a04cca8b0c71025e119844e81171aec06b95211fb61f2a035c2672a4900ce01a80330d4601ac23a94e3207a3f2483d902b29de211c1dd839907da23440d5890503ba40ec0c5406b806a1a8c09880ad011601aca1a814f096619a4a9c909080d700d401980ad011601b4351813109aa291482981510cd2) (q (ReplayFast.packedGroup 6 0x114c4e64509865a492227ec15b273913e619691f489d302d447c88b709a70ca4269427984220cb4346905717d6216c1ea83d11f82207417d827904f64a6a0eec1dd1055139e4b4830289b74cfc132430389b60c0c57d44dba99e040c26d8aab0d1a139c5de83cb0429139e10985fd106a278226dc28f0066278226ac691213e1adc339846b20e21f4426a84e5095609dc2d4882e89ab11ac83887d109ce1394920808501ce1d3c9f844d382ae2142260c28f006503a65ae935d16c203a4360868d16ae271c46d803304fe130418c832f111e216c43190710e2e3f8c51c85ef043254dc44f815702d6058c0dd8b5506e636ac59e44c18d1a25d45af40e996ae271c56b80e909662d542ac8a9b065a1a3446d85fd111e2f6c1098f2f0a422174325863f1a86055c17287d31fc628e418e8ce7168a3454ac444b9830254da259c51118ad12be23684818a22304a074cad716be03a45ac85d30b5612ba074cad716ba12040749117153503a65af8b5d0cde2b5c19584b301d228e2259cd85096616345ad44b389662d72240cb5f15ae2d7444e84810b1a2d6c259c68f0bf22d7c56b8911095f4d745b0448186561ae46c28a9b04ee0b9ca0f94db0a961e4c2cd81ad25fa17ac3278b4528921204a3d868f16b5122e3009125091618ba256ce2d0dae3882255c50d1755128e012868689434694159448d8066085413e95dc806b0b9c01a448784e227dc3488a1688ff086c65040299152308401444719bb6267a232c6830d421b62047c08f293d114e1e58032845713c422e4001800208aa07dc00101f5113e000860e82db00040b6444580022fd221ec0010c7110ee00085a6822b000408a40b1800202c221cc001191d10ce0008cc48863000464b440b8002102a20ec00118f910660008c9e88230004665440380021062200c00108610ffe0008a7287fb0004a9243fb8002172a1fcc0012abd08ee000823a878700041e143ed8002438a1f4c001127d090e00082428537000414d43d9800221921e5c0011665073600081cc873f00043e543938002113a1c6c001121d0ab600082ac870b0004b204373800224321b8c00120c90d8e000949c858f0004163435b8002403a154c00105510d4e0009496869b000421c42bf80020afa1a4c00126f90c8600084aa863f000494540ef800203ba183c0010b9d0c16000866a860701b410a42e380da146216ec42f177d04be0978606859f1e9c22b42cd869a10ea158c021004e0fac4504289a89e1282143d271248e49745a74069861a01a2142c6790cde2792138c68d158909be00082ce84cf14548ad42518bfa17220f9c5fd0f2d073e2fe8a4e82df585468541598d820562083c1370e19031e27f8cd2812b0fec687403b80761112044c1390fc501c633e8956806f0e9c1c240098cfa254a000c271000216f42da800926e60b32004c37100030024138800106b200dc5ee8089036a0024699800106b22a545ee83ef1a4e09c42e285b50a7614f46398483027a2c7404a8d1b00e218ac1378af31659022600083590012094201bc00904e2000401b8d330112247c62a828507e606d46914089801234cc0008d27075a09c40188c73090604f40b7808918aa0fcc69180dd00e218ac97a8cd507b2338c063891713ca134c0b984911922041c0be8a52811300246998d27000231cc241816f027a14ec29c8267075a09c4018927b01aa37cca208fdb219a319401d808900e218ac97a8cd5165a338c0f98be11786252c2694089801216f42da8631180e33ea01bc00904e2257401b93dd18e500de004803718aa000404483f3039e348a044c0091a4e0004241803718aa09c432d86651692271468a81730112324201bc66104e216f401b4285801209c49e3800106b214e467d85750556338c5238b7084e30024653426f801200041b1862b03e63352128cbdd039f189469a416f8a7214ec9e240a596960fe45a640719a6a00261a4800900ba4bd48814009839e00249f28c9d039e00249f281cf050a073c004830304a201c42de93d702064eb436b870317be073c004830304a214fc29d807127ae040c9d686d7217e0b8c0528a810b8a199429e82450a0a13f4076816f151600a4598826f00f61244138425180e2073c32d85bd0b8a199432986270c520c8437b83bd095e10f46a082dc839f00241a481b50b6a0c1c14340718012196c33284d727d20eec97084b880130d240048349056201c47ed8251060e073a128c5b51fb616f41fb835280e30ac42e385b500e209440e780710512189418242898b6a0d242de83730c6501c62de85b5051218c41a480d5056219942e3866700e20adc9d1943d16710ac61a4865b0b7a0d6c183831f0562503a183c30706910dce6df896486b716f42da828906a70c1c31842858c5632ba0e7c1cf05090d2664e8caf0dae4d74381433588b6140a038c5390a764bd40389430859b528c31841cf8cce14e429f82cd039d0c7e2de85b50c5d0a161428cce860f4bb46df8648859b0b3415b42bd865a26fa143c5bd0c6109be29d862702de27e40a0800106b2196c332853d0ca60e7c18383cb04dd09c614382bd063e09c400085390076318c62e895518b509c615e800100621c3c2a9872f04e10c7e00080311a56319c01d8552860b2b1c3298d410a110c0e10292c285c70b8c0fa81e919810b8e67281e7198d) (ReplayFast.packedGroup 6 0xc0c4ef810b15f20c5c5e385fd06561a3482b885b1f82507c55480b512222f1438885470dc20c7c52688630e2e218438a86bb0a0654f4290834102f62ec417282690c1a1a8c5ec91e5082203bc021842a863f17f40858af906561a34008905684f3177413c4317862e2aa405a82650a090c5e0858af906561dac9a08bc48217042c4ef42dd81160a7418a410b80662f0c2808bc70d1a223c42d8711062e2f1444d810b05ba293218bcbc30a022f1c346888f10c61c5c19783171fc6293218bcbc30a022f1c346888f10c21c542fe8033016a0c5c3609537248a17bc3cc879f03760c0c281953d02f62ec418f860d06c60122280cbc30a02152c5e24501806602d4132831793be00cc9ae8bc706320c5c5e285011499152e9ae86c30a7a12745e3417b8d1a223c431871710b61d5c197852106820b94134864d17b22e0407e851702f64a3c04d84491a0d12765e2866f0d1a2f142fe832f25ae127452645478bc2177c2f18bc5177e16045a345398ba616aa24ec505093a1b2c57c449d8a7221247cf8ff1093a2f1229ec03313bd127624e8bd48a732f14283d2711785127618185150a2e2ec45c08237093a2f0227dc27703e510e626b8cac800f001c21c442b800e10aa1cfc007073d13a600384e888ff001c23f4029800e00a2158c007056101a6003806889e7001c67342cd800e0b3214ec00705391386003860889bf001c46744d9800e163a262c007101512ee00385948927001c6554473800e11ca223c00715d9071600381c4886f001ca2d442d800e1ad21c6c00716310dbe003838c854f001c4684283800e13ea082c00711fd02ae00388ea80f3001c1414063800e2352030c007086d017e00388c680bb001c2b64049800e22c2023c0071049011600388aa8087001c451401b800e228200cc0072049005e0038078802b13142944007885a001c02e805f00c2152c031801512d61b0c021804518e214147424015802a0124021860507ce111a00ac0150a96055c0038049008a124c26c80171d461e4474d8e13093205ac45c4017854e085200ad50f06524d742a5801702d6235c003801511de17640ab897d0cde45ea00bc0070d860054283805d00be01842a5806312d6010c0228c711d0900569ae8901120625444908493126a136428984bd1d45001e216800700860114a87819102ae4d744c08333008e234c4b389770d1e3cba003c54f003210b424984d9042a006c03184ff06de005c00a805d0156017c0248043008a018425d81911b1a13cc5c1846716d633cc69f81050a8e373c70780071d2d124e02f8049008a018c27084b08033153c24980330796124c01980b5085a178400a92dd0dbe153c29e86bb00be006403184df042a32b429c82210839153e02e805f00c214f4031896b085a152e0228043032114fe30183068a7b10b4199950e86270c6c189453980ba018c1f383e108cd14ae7c287d51ee514667f786ea86e717541b944fd893236d225dc4bb1232130c48344bb9d7a12f4496449380be01740cd935d1106010c02281912a1e055c023833310f621a43498f2e808f01240238601257d11662c1892282a74bdc7fb8272804b006c0108025004e08840a9445594be064a21cc0b511aa0c12215c5f1060e086c22c44278a1a13f21cfc5e50d7e03ec21c437f8ba20c121b9c46d07a646d21a2c79510be2de2190c03313510b56206891e846309ac00641538d7617841b9411b83a6073a085c5d3283903de190908c815b0a949c5409381a60e5421a85e3012500360068e7681471014281400d9e1a14e470e837f01463c140a880f71c82039c0568da10086033c00687c700f23bfc77c83c109363bd4a1f87bb0e960482056c0a31e0a14e470e80ad0922126c77c83bb25cd02b605980f701463c1408583c507820eec056410b8a72387407b8e4101463c140a8837f021601e4a5180bf1dfe109c96087330e8a20ac118410b81ee14e470e8e4101ce012402e8ef90856042c3a3811b25ea3b8a085c7350f5e0b54a1388671aae3bfc1a28ef481ef14ac0bf8da101ee3bfc21386fd01463c1429c8e1d06fe04d407186891df201241dd945b1aae115416a40f783023bc40bf8da101463c140a8837f01ba0f141cf40a38a72387424b80f71c8205fc0c08da1021605240a78ddd1056000c3a187471dfe1ca439a80a30a32355a051c37f00fa030416a841f19460fbc05181c90065042e07b8e41280e042a07bc5391c3a125c1d08eff0a72387407380670e861cec06e81570976066c97a92ed036a3b8c07b8ddd259a2baca0c8f0b1dda58e41478eb7080a0db4651860502a618ba1d0c4970a461e3a085c1811de205fc6d085391c3a0dfc6ee80e300063bfc06e810b073f2d0412e8ed8823714e408d8e1c86ff36fc73b434594fa18141cf4231a7d2377207bccdb01ee08c2085cddd07420f141df83b91e0a3bd4b1c8ef9027a0d14215849306fe1edc39d81090982042a29cc1831b42050c0cd853b1bba05f472080e51e1a035406e8d5704623bfc29c87c909c63c2c1f785028a7703ac97f45398306368437e8083084e02de49e80b68a5b0f1c3b643a983ea0ea2295d4071bb9147e94e802729610e7e66d80d9080e0e7a28cc07519b603de78593e307ee03dc27cc5e501f5114e4e684f916ba1464284845310b624745b244f989f22d3a28cc51116ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7442ee8e5101d108364f98271111e21743fc87d3016a178410689ef04be2772106c5fd04e21bac42f877b065e232c135820d0ee214c42eb81d113d624c4398822e83a327442fe827113e61bac42f877b065e232c135820d0ee221ac43684e3036626d411782790e6106ce2f08158835706ac4c441b191ca27720d5c6e9090e004a0b3c9dd117627ca034c28d00d1040641c8317106d02a6a0f89c28143116c30285e314ce454a038c03300e2270c4d6847f08da15044dc8a171d7a2fe4173877d0f9e20dc99a84850a8a1aba040c725106e2502038c07109c61b040198081014208641a982e2810300cc0408a190ba611fc2a089b900e202a410c80a081532864360846d06a64d644ed40a18102138c282803300e215043fb89d50066020450c85d308fe01c42a087f71116276a040c033135a11fc2a08a1705ce020475e86f9132a06cc4028a130356074403684d71d961b5c75f40818066285c23f8ebd0df226b450b82e70a8226540d98805142606ac0e88ebb20763b32038c47f001300240388033138501c6107836107a60c0c16c821901021fbc3f690730fa6214c050858100e22862040c3030432572c1074071863617bca94400982020b64004854500e21f3c0408b53139e02862368680810301c43e787bd020200242a282d90362150c01782770606088c33f83d308fe11b4933868102ce12141fa80c9076a220438d872927d6028404094cc80e311fc16c82770cfe14c435b846d0e4a040400480712162558480083d30a8615e4109881f0abe284c05489f724a2276c2128a170d4a0dca054c491090d01c67f890b116a6273c36685af2b75002600485af052e42c40388b532b76273a038c297001216bc2d082d904ee0c0c11181010cfe11fc85885310d6e11b41b0807110ee49ac43f8b0b2ac21c9419e880f092a1a943e187d707ea059c06480a906850a5e16c8807052e49ac23f4009801211b423f400985b209dc33f85310d6e0b3c0048724859f0b64403829724d627a4a6b8fed0d990a5e3be827716a60a5c4e7400985b23fc436689cf05b23fc436681010a621adc1e985d5103e27a41b0807124d621fc5858009101e0ed424a87c307ea032421282ce86070b6401989e9139e26544dd88110eea5392080c47f0202083e01989ce82030b64830880f0fae221c0808885100e42c4a96807f06c211b43408ff109ba2cfc1e9867f16e6148c1d885d50a621adc440820f0ea6507c0af420f819200ac3dc872d08ae02842128421103e1c8c107870a85b300cc4d6416788da0d84443813d090903deaa08b8481df4e040cd402980520cbc16c80b50632178437381670a0600a40778333060602d418c859110be205c0ab862308d2208c0b1827f0d7647a41868069101a10ac44485790b1a0de4185882901ee2ed20b3c26305b100a616c8319016a12743f9871704ca00a4a9b921914b20ca47f1402985b202d418c85e10dce0994181849d21621fec07786bb02c6059c28184d50a1e14345c58bbb0c0a00a226ac52900da32ca24ec0ef093a0b62014c35308b60874014449d863202d4036909d02ae0c0c9cf826517750b6616c8033133a279437c8ddb130d0b6616c847e891b3a9c8578e86809f013c71b42638632098a23fc03313d110ae0b380ab1019107693982ea87e32fcc29243898a2a47ba1b8c68d095d0d0610a8ce119b10cfe28192dd00650cf633e9185090902a605487e4863f01240d643178f9a1352143c2ef038215a20eccebd10e600e487541ad8d4610420bdc4bd17d903ee019863a814b4d740d68b5302f62d342fc8693065e2d4482b885b0e22076454c80a5102628da052c0fb15aa10bc052417b82f62d4c19781ad169a2d3c84388610e2a03ec56a85e114f60c0ca9e800101d106b60d6817a83b348545a841ad835a2d442f081d916a603ec56a831914f609a699d850283b306b45a881bb8e02475a0d6cb4f0c020cf49898b5281f703ec5a681bb16a216ac2e981d881f706b407d8b4f0af607661348b4a83772d3c19686bb035a03ec2bc868d0d42084c2fe81d91e5e223c6a18a9910be11743bd89c502b6042c7f1847d08f6178451b848b227a4b7423f84ef083906b65a7868d065a217496740fb84d22d2c07d853916a103ee5a787f90d1a0cb44de8a9904d22d2c65f82e50ce21aa414386a104fa1ecc1b880fb146e537c2a481ad057223840e740fb88d2178435d80b5169e1a3418e82b5060606ec68a8049244e03ec085854d16750a1e5a787f90d1a09a45a58cbf05ca20545a685f50aca074c4de8a9904fa57745a78269169619c434686ab05ca1aa468a848d138909a6196826910b60a1c18b8b50850f0cb41c49087169a1a8436c866d016a2a645a782770d1a0752134c71104d20a1c5a8426982f611945a6832d210e216c7e08268862f11948438b4c84d30cb410985fd18da350c13a833f1fc60b946b88a3682f700cc4e2410b81de05ec5e240ef97864d045e380ef149a1a3400940ef81de0c7429e40ef82162be4077817b178a09a452692dd15522f0c13b831707e22f1a18bc17b178a03bc1348a4d0bde1c04372426982f62f140778269178e1c04684426982162be419680ef02f62f146d18bbf02162be42f08bc30dce539c05a8aa882f7141c4248ff11786042c57c817b283e2aa20bdc6c3093a4d745e340ef9786) (ReplayFast.packedGroup 6 0xfcc62792df1935010629b8533029a1db40e8403f993601040268cf5090600fc637404d8f621d9c02687a50e561e6c3d58031001e31fc01e804b0a6e14d4a518cf100a202fc06d80cf01aa01646668c5f189e01ec0f881eb284601f46618cdd196a088c38280ad01c631ba028d4a319e205443d88767009a1eac3da8031001e31fc0288cef287e33f2028c79b0f62003c63f803d009614cc1dd87c703c201640658ccd170a07fc66180511969013629983ad07560ebc1d18cf519e233fc677815101ba14b44668cc30b1632d2020c79b0e7e003c63f803f18de4b342608c32807f1eac3a0800f18fe012ca3192fe801f010466180f5028a0b14674810f19d6003c0f081e903ca33fc666805d01a2097462f400f81d631bc016810f19d603d40208cc3007e015467a804b0a6e14cc0eb876700be08040898ccd001e33c41d8804d0e39003e1df80df001d044e07a805f040214dc29980411986075c3b180eb18de00b40878ceb007e015467a804b297e33c41df88d91935017e29b85330082330c0eb87650ebe043c67580f5028a015467a8531196a281c111811307620ed46788cff00be08246668787044e313a089c5370a66010466181d70a6203d407587690fea1d9c637802d021e33ac0a2803f00961c7405f84470b0a33fa075c0f50082330c29b85330a6203ac7de8113051e32d40f190c4821f043c9708c6e821f015467a83ad01ea0b1467481450082330c02585370a6a14cc241810f0f621eac3cd87670f6a1cfc0eb81e903ca097467f8ccd18be081c1de818919de32341c091bd083e4be462740f58082330c02a8cf50a6e14cc66e81e703ae1d943d492e118de03d46758121875a043a07accdd0082330c0f385370a66075c3b2805519ea1da43fa80f519fe4b846378bd90ebe048428f8cb4824314dc2988291037103d629985310d4e07d41da858680830b4c67482c919ba0b4402a8cf5009614cc29880f519fe1a9c0fa83b50b0e20643fa87ad0f521e34176833b051e326c6668fbd0286036c0fc8c6f002e0a4465a8fa30482313c0878ceb076e0efc6778cf100820f3a087c5350a62120c1b340f585a633a41648cdd024204c41648cdd05ae0b4402a8cf5188e03d418284110ba23ef465a8c6f0522344c1e640f585ae0b44623865501ea04940878cef077a17da092c12519e20136062804d1935049605f81250a59043e02a8cf5074e010408782c919ba012c62385370a6204e467583c30ad232d47de802f18de1c6c1488b9a8273015467a83a70082012c29a85330a6200c4a0180590f121eec3cd838306ce12fc24182ed09a231ba087c1fd059233741688c47021e07b40f880f5196a33340d1856b026204ec7d181cb0282164c09c413b84860a0c1aa4139802e036c64d4055828e015409c8cc30592337408781f5094a514467f413980aa311c0f381e303d204e466e8cb519fe1a8c25284a905820f2414d413983ce07a466e945319fd015664d85370a6604e466181d70eca00fc9708c6f005a14d40be8c8d01ca0154383413985920b4c66e8ce9193605f464681470a6a14cc19d8ccd01b607e43e381c5030633bc6788a7f18bd048619d8ccc821f311c0f381f503da330c67f8cb505a20b5c1bf407b83ca07a4666842d19fd012e0258c9a80ab020c026c18318bd012e02a85370a6614c40258cf5027a04e409f8c6f18fe33741648cc303ae1d943af8fbd051e0a94106404b827631fc09b8cdd026a31bc623804b19860b2c0e6404b826e3374026804b00aa04cc29b85350a6614c40eb87650ece1d7c3a4810f18be033c0bf8cfd191a039c383812100f601fc24d8c4f19de512c3e382230402281c65a410f8ebe04dc66e813518de015429b8531030a020c03e8c8d189e043c805828f041b06e465a4185809a012c29b853504ba1c1c67480e70302323209dc185030633a462f813b04ba330a09dcc4705920b5c66e813b039a31ba0e8c1d7198506c6081851713ad06be13f84e8835701b44df4167941a01c450040f7898619bc3489271109e1f4c3ef87f9037a3e9c2bc89ad01ee1ddc350947b06f24b4450086bf08ba27a42348289091103de2618691092203dc938884f0ff23e9c4d680b50cde06f42bc87d30d8636141928167139e17a478089e882cf252c2cc8a0081ef1b0c38184d71e85021601a935d13ed00d64f98035131206ac4da8085036203dc36b816707ce09c4ab18f2e81ef27cc0d884e310d621b44ee88bb133e02d449380e90bfa09e2042c035035626d404289ef01ee27c4584858d265e4ce469740f793120cb410885f51a86290c4c440858bc227cc4c481670c0a107c435886d001627c41c580850af218bc3168d2f01be03da042c32d04e24b6433883410d51002e2eb8671065a08442fa857b210e2084a0d906310b60d1c4038fc12352152440e82fb10ce06bc042827b001500d601a81ab936a27d413894c282cf27440b389f304e20cb42fd905710ba09f40d8820d0355059e0b3899e8363083c374863b0362074401a8988836327ac4f6868d0361083e374863b0d1a27ac4fa91e313b900d613889f3006a267c13e89ed111e217410689eb13ba0d041b8420d8ff24b7418e84ff13ba03a44a082e50aae466c4f7403593da19d42fe832f19be00d20e8c9f308e2274413885fd065e223c42f877b119602cc4f6820d13d6)) (q (ReplayFast.packedGroup 6 0xf497c8ea71c223a14073944107ba50842f880cd12b608f412283ff0802398c1a68e752a3e3a7401781eb1d32032c24d8089074a3a845d183c1026604dc59082ef1cf500f60c38ca88063061c71a402d805a010471a402d805a0104742857500a2010473d80311d4204fc016803f25c238440738e851d4e010c24b811d1d3a1d1c029804d077200f2029d2e109620ee421a84911d4204fc6548033031e0aac70884b12c62398c073811d0aba1d243b3858b012639aa028c04100623a84654803f0c9e1974137804300a23a7402984b10d3e10d481783512811014e020865d007e32a4327826f00623a84753805100863a7427b8eab0dea116c4b040518082197401f8ca90c9e09bc70880e71cf600c4750813f1d4e010c24b811d1d3a1d1c1ca804d9d3204fc7558d4f0c5618940158ea918ee0ea2021ce1107423a9a018c02d029a0b6c018403d82de0e52018c02d008232a40e6814d00623a642538c688063010401683d9007e32a40e6864f04de384473d803109363a9a018ce9d1d0a0bcc74983ab006204dc073803d1a9e13ac064812d1cd63a9c02193be80971a8c0e6404383da07c473186771ce90106020802c807f00b401f804182920dd201fc03f1c224b84016403f8232064a016cb7d0306033c60f803f005a45540bb8dc314a2061c6f792f50742378c602833b0c56103a016cc1f16fa060c01f80cf02e645540bb8d47030e294497a83a1180a18ac016403f96fa033c6a48dc70306381401f915502ed00fe09e80fd01362df4067825502e6061c01993f1190a29441478749092e1e2c0ee803f029e378c75e833b05da041c71f81ed1c7638e411f82a2807f03f404d819b16f900b66aa8d670676356a00cca2f0a09003e745800f003236940618eed018235940628f3f017e010c01f8e23008237b45b68f4707ee09042be804b2292077200cc00f00a602fc0218f43007e388c020801902fe021ca208e4d1e962db47a3840928aa3cfcb1a85230ac100660078043007e388c0208ded026a35940648f3f16da05fc7268c1500fe3d1c56587512c6a138c051400f89ce010c7a1800f009a3cfa007c00f008600fc71180411bda2db47458f4701ba012c56584c103b9003e0218f4309ce3d2c2918f3f01a63a2c01f8b6d1c4601046f680e3026a00b401e80670e861d1c39d800f2182006479c9635260a13040844019877e078400c814f002d003e0218f43007e388c0208ded01c604d402b83b1075a0ed40078f3f1e723d34745829d1e2a04743a487430f161cec02891491866133c1764051a85610147a34043808600fc71180411bda3c941e083bb1e764fc479c8f3f007e388c3a387af287e3d2a021d4a31d1501067458041036a3cfa020c04109ae3d0c02080431e9501362918f4a80833a2c68292ff01e206b49e3403f9d1604c40be8e4d00823d0c7a581831b4a14ec6f68f4700863cfc06e804b007e3054019840907ee02d492a850a807f37b40728f43027a020c08487390e9a057c17a803e809758d404a83bf080a119ca248c788087148c10a4041826204ac0be818300824bfc6f64041a5be39340728da5010642747a58d65182a030427380850a26143405b403f82c2139c286808480333c540f680191d8500de02195b280333c5468281e703e207d476d8eed1e9a51741e1400f874e0eb479d834b1e7100161018551294d000e0078c7f003231bc071804b19ea01740338743007e33ac0018533000a107c01b8cef0082528462740058a6a14dc0078c7f003231bc0718005007a1c1c01f8ceb00060efc53e8c4f00fa33e462f84052931012e02880028083003c63f801918de038c0028003007a107c21a8c5f018201f4026401980aa000a002c03f19d6000c0168c6f005e32d40158c4f000a33d406c84070a6621e41df800f18fe52840e18d1106da33bc00c84b519fe126466e86a71251001606c83bf029a070c00b4003993600fc675800319ea0f04678800f18fe00f402585370a6a05440028c8d01ce01ec627802b019201fc38387050e4e016462f80cf002e0784020871b18de0e9402f944480b3003c63f80e700b1010629a8537001e31fc0028c8d01ce01ec627802b007a01fc383876519e2032401f8ceb000633d41e0804b00de078438d8041076633fa03dc00325be33d2002c03f19d6000c67a83c1001e31fc002849119fa126c67791b902fe10fa002c00f18fe501c63780e3005a00f429b853510561d0c3a38707000a02b4627807d00f502b601f8ceb000633d4a038c6f005a0f04678800f18fe00f4025843702fe078462f80c52181001601f8ceb001e31fc678800319ea501c63780ad19de51241f7834b10561d0c39487490ec214dc2988057076633fc216929d199a32d40db80050446520c62740ad8a6a14cc594407b82fe317a02fc3ef289233ba001cc9b19e200fc675800f18fe00f402585370a6a000c6378cf9280e0b5497f8c8d189e0384015807f0e0e1d0c08e805d801e31fc24b8cfc80b3031401f8ceb001e31fc01e804b0a6e14d4383804d0e86107c211811d19de12448dc4003800633f2026c5370a6a2112001c00f000631fa01fc5350a6200fc0268cf5075a04841b28c6f07de016467883f3189e247c64d4059807e013467a812118de01560da8c9a809b01346788051878a519464d404d8a6a14c401f83ab06ca) (q (ReplayFast.packedGroup 6 0x3e14524851314c9024e96e8a591492225c532409193b6284c1be89f680f32b8403ac45316f500960d981110232026c05a860b09fe0f9c35d802500ea49142f7831d29ba181414984f908320e7c082827d06d205941c280bd00ae0f941c8838709ae0d0400b828726220adc80d859704864bfcb2192d519ad01d601280750222046404d860b00f2503c1e584d706823a0a03cc02500ea040408883cb013501d608c860b0222026c1f386bb2bfe1784302829304fa0c1c0cd92f50286052415c82b7034a503c06094ab00ea11d40494075868238aca278dfc804b044404d83cb01e218141f382930bc21aec183811d00f205941b181110136044c078860507ce0a4c2f086bb060e047403c81110136135c2f086bb0c0a0d8c27380250442069c03a8197002e117c0264075a5c24aac9ef82e100ea06341cd94aa80f30464273811101360f9c35d8faf150601e426b865d08fa02440bc822102260ab40d386d701d64b8415082de812302443798fc70772110a08ec3e70bc21aec302830701e2046405782930222026c27f812909ae29e408e8a8300f219749188121003e02440928dbf25fe4bd4595412589ae139c0c892e11a9a03aa090ca7909ce1aec0bc822102260ab40d386d70aee013407592d516dd047635d822b023103c608881190136182c27f83e70d7649142f7831d29ba181427c8419073e1364278816506d202f4078839108e503c630285ef0d760a4c27c831d29ba02f41f28473070e09f41438017056a0adc80d859704864bfcb2180f10851046652e8fc902220f9c35d809b0f7e5634153821502d253bc03392dd0cd2197423e85e10c0a0a4c18384d7034e044c656845f0c4a50bca5581891669044e97f92f5032d04461478033010217843058159021e26fc13b8bdb0d2609c40948a0e821f020450b410186820b0a054c1f72bb902069a0828f006602a434680811f6a21743fc82e7128201b42ac89b281030a3c040803309ce02a41738101006a27ac31b80288203139c054868d021d02a6040828f0066139c50082e713d2059c75e85e70d0643f43c980a9090e27dc080894081530a3c019806d015104260148b048203143408040818b32139c147803301021a340848085021f24947d4410981021a34173828f006604243ed89b2821355c443a408189ce0b9c1478033138627a475e8081207a46c4a71847527aa50dc08482371506284c0ab868f0656257a084c9cf13b6579c22588271e390206147803313d23af44e182770d720b9c33a8487010a3e9c235883901021dfc2988533266a283414c8a12820f354436b8d4e81eb044415584a280e7550413984bb270a01cc58f40df80da27ca056c69d01161784056405981be0162078c3b9257503861ec8b3880d300cc034948b0302224a034c03304fe038499d906921460ccc84e944b061a0a3401bc069101a140c1b5803681d7049c89d40439d7a19cc3468511008611b431b827511ce0b9415b87cf2b11039e06e844f07ce470a071c3cb09ad03669cf95cd0fd9034661b885f219d00260048c3a8147144c074408f9636143c57a403f8a2a0dea01dc68d1d7a12ba00cc03b20860ccc84e821d01a205ac00c8e8505ba05f41294019807602d400c403b81c600ec742845b04d100ee01d883301c6427404783332a6100ee13f803b02961b0495582c7061d00ee9b780e31d0a1c0c30f86250c56184c13f86c10576080401f803b2676028c06c850281cb09ac53840d982c6038c74286250d82036422240a3a602028c91240e384fe038606e81b525ea0ada06fc25b1b2a095c6cf40d184fe037c068935a81b3087410c842a81a7141475540d1840a118200bc2ef05e2005a066c4b923d1032e192800e812f451c20a8096819311ac41d837d097a1f12062c84f10ba4732061c7cf0fa63e7c42791cc818302ec11040bfab6e2d0a05cc41f0732116205bcebd1f0502c62f18416815b1af429f409b8066021a04bc6470149025627e8d82803b007401186a3025d022617587150a224742043c087134202244cd935d135a0c84328899c81134d744d680871342139c2888089133e11bc34a88e70ff6267425e8528811308dc4d3935d135a021c4d084e70a2217d44ce937f0641021e2738321010e19bc9ae89ad0d1a02244cf84c30a2a476a044d35d135a020c09489a70bea021c190868d07ce424c4888996810f26ac19080830d7e139c04384ff133a266404484751f8a04a44d38873134a1a0c0b481650d4620c409884e081270e3c262408986424d744d68087133a139c4cf851509ae132c3f48266810f020c9ae89ad09ce3f244cf85150642130c56f4083864201fe03f899913364d744d684e70f02267203fc4e706424d744d68083133e130c4cd8b9910ba145c03f899c8107020c8d889aa8107266c273935d135a0c845cc8bff133901fe3ef869717e6269a03dc323001d019e05a88c280c70af450b405f82fe00b202ec0b5057e2f6202ccedd1dde09646d3405788f60d5a02ac6210865014e33888fa80771b0414a402b805600ea028c097017101360ae8cf280871adc2d1404187fe0ff201fc3e9081500f68f380b0805f1a3419884b7259d00b6016802f284200cc0c192dd17522372017c02f032600b401980cd03364bd4018cdbf02920722003c063000e10c4024402f805a00c40198187031e) (ReplayFast.packedGroup 6 0x130c25e8029279500460118007131600fc27385150d2a0044377403f804600fc19c8a00807f139c248850d0672285c26184e7000e265413589732a8240b40128f411f0a1b5c3158cac804b054c003d35d007e139c0038023090e016c0128051010e02044f98a1708de462c240907319c200a415e82ea804b00fc0128023009a27f202dc03f0046009402689cc80a300940118450809b02042288086807f0094011833e804b00fc012831d0065009601f804d00d200cc273800700a2016c65980650966091c68b84bd0049019601187a302f6042a02dc03f009a0144034800709ae139c0118f4100b62584728832b030e3caa028c0e3007d0136273803f000e008c0268081013601442618ebd0f4600a457b815b096638cc65986c704d9016e01184db18d501360268051800e0932026c4e7000e135c0118e87009a011422d818a808b144c2878bec804b139c003802317da2c34ac8827f004a302a01fc007007e020404392450e02008c31d84d706820c747a0403f804627f402289d7007e285c00389f309ce14344f283412bea1fb43ef86970376283a022c03f0c16285a01fc00713e6139c01189fd0a1a0cbc1a0841c800f4d9c00380230066026c04089fd000e026c0408033007e285a012c023063647c401484d3004900fe0038033013602040d584e7006b144427d402584320c4a003c5ef0d76001c01283070436085c18f4025a48a0c7496e86bb000206b435180250092029c30a86b0800f1a8c96e8023006a1aec18e80070092104201ac3e30a05001e013801f000d009614084308047008c01f832d09ce0bd40288045051e016c037868d004a00d428a87e710ba1f4c3ef909f289e4902012c05b00de3af402884d7004600fc19684e723ea009407484ff1e9e0d74750402580a2009401f805b00de3af427385b700460cb48fa868d00ca004c51f406587de008c02d806f1d7a00fc022805109ae0cb4012831d1e563a0c032818101463cf416686b280df016c01f86e9008a0144011832d09ce009403792dd09fe01d48fa8b910a2e2812037c05b007e1ba40288023065a139c012806f09fe01d48fa8b911aba2982037c03f00b6014426b8023065a139c01291f51722298428b8d5d1eaa3e04753835d1a29016e01f804500460cb4273805b0a2e42a442d88611f821c540378fe5014a13fc96e807714a901be011803f065a139c02d85172152218438a885b1f820114028806f09863f9407484ff25ba4bac03bd5a3254101be01f84e70b6e016e01f805100460cb42738025170e2dfc28a87e710c21c54a9e405187960116011803f004a00cc041808104ee06c40f94023804601445fd8087010200fc01281b11f3a21743ef806d17f6021c04089e5004a275c01f81b102d6139c1a089f30cae1a5c4e68a0f09fe0f84022810c80a3008c273803f004a01444d889af137e1e044d94051a362008c273803f004a26c401a89bf0a2e416c26189b310ba1f7c34b83f08047178427386bb006602d402d84ff07c2460496e8a7b054e53bc00f8023017a01dc08a86250156014202dc4e7006600fc012806f00b6218438a809100fe145429484bd15cd0246037805b10c21c5401984e7007e145c7f283cb01d233b4294405b804a00fc01985fd09ce016c03f85171f3901fe1e58ae880df2fec019403f807e139a02aca9701022cda01fc06f2682009402a89cf13d2276c03f83cb13ee00fc58a8a0d08ca284c50e80c880ff01bc9a08025021e020a02ac06f268227a48d889f7097a13fc01284d7142e020403f92dd132a09ac27f806f2682285c040802500fe019c96e8055236217b44ed86bb0122508408a84131b363bec2118ef6812313fc0379341142e0204012807f00ce4b7402a91b107c217b420d80c72372189477b8aa30121015635d80550c56031a049cc0b01022ae2037c033012601bc056802500ca1c04b1240ad80de038c38082fd0159038e3898032818312f468b406f80661c4c037407789fe46c421c406f806602d4060806f09fe49b2037c0250bc21c04301806f00ee0c22037c0250e0242e432e865f23ae4d9c65194bb0bc200cc05a82652b260f1c8e192f100de0fec2cb80f501d60ae40b48165037e001423940c18066038c02640a3806602d449380d5123e37cc97a84f2812700cc1e58093044600cc05a802509ae32cc06089271d0649ec7a08d5f013e028c5a140c19966135c0498033004a030407884ff07c24a84750938128ea52140be81019b7e4bd40e440f184462d0c04f936b24f652f402640c19966135c06080f10dae0b0c26b8cb3018203c436b80330126009435d92ed00ca04041ce90e708b90406111927b1b7e4bb431e818702fe060c0cc8149046503c601294ef1d424bb4032805f072e1162060c033063232cc26b8093044613fc1f09625254205a40b28ea1017b17b435d944b01de4bfc201814f032d024e0198025012613fc8d892dd09ae32cc5248a650a263e02049c033004a024c5a18a3d16f6029418e8ebd0796135c07485131e81024e01983cb004a00cc0498cb309ae02f40608a4904fa3a0c97680f12a9a48cca0382b081e32e2c5d283771bb10306012803309ae32cc04980bd016a112c29788010ffe1f040608c0b17762994afd85ef1802071c87e82e50ad10306659844b004a135c2898ea300ca3dd205ec6d7063a)))) (q (q (ReplayFast.packedGroup 6 0x12cc27340058006008c002801f0e02308c0058009004200a410f8b368053000c18c80688043000c0118005003e1c04611800b0042055c0ad8263166d008600f8701000a040c0118c23091a1434605802100da2cda010c8910011007e0058067003e0084008800080430014005936126822cdc00180231846056c0818bad2b0e587200fc009000a002c9b09341166e084400180231846056c0818c0b0a1a109c48e84f50fe61f743fe8b7b21be00441808cb317c6135c5d686451cb23a8c293903f02fe05f421180948023181400382f7014100160048023000a004458b80130d2a01b45f640119dc20022002c1030a2200242468005000e0bf41184005820614442468dbf001602d42f080070d760044373800524f6512c06a816d03f6103497a84a0800b040c28880030012123400f8069001602d42f086e709661ba46b1809d013e01e458095ff1e8212f426484cd161a00147a480211e260a942be8131131a118c2584005a5da001c3128005131a580c05892ff25c20f7c23c864080432c0446288c90206001c0fa85890ac61a4c2a088e521ae2bc200fcdbf0016002400380211d82189c2be93e5003d00866df80070d76512c06a816d03f64bd400fd0550565004600181030a22123497684b30016178400386bb06321b5c02f8011003e2d8c08a944b01aa0234057804100422bc430080b8803f040c28880031d9e231446486e90012001c04e809f0452089411380791e0e586c313902d0afa4dcc5788f8903de04cc7c080d1076a1622008c00b0632040c0018511091a001c01182ab0022007cb22944b14a1004600583190206000c288848d096600449778b0d01823e02008c6a30206000c288800b053e3c841558dff0632123497684b3051e001c35d823b00922c04aff80ff1f02120c7b2800523b23e241f181f501de050c30d8e2c801700cc0014009800600cc0049341000e008c0088491001600a454484e725d61a54257400b80124d04005401180124d040038a611512139c52a800b0d460042005c003000e2a2427384b314650026003802314d5000e00593670012000c00389888017139c01a800b0012001c4c8803b130d00d600480070046262a008c319035d002e004800713290026004800b13d2000c9b389dc8017139c004800300461aec4ee810b005214444d98211065a159c1a2877b001609f40d6846913ca1a3427285a50021002e0048023005226cc273800b13390046135826110b2074c17295dc8017008c01a810a8013000c2738011007e0204043804d001202144e883190086182c4fb400980a2002400390b500160f7414980a080a300fc040808709ce004401186bb00aa00e4351806d026206b413e80510aba11e4813845505e20bbc97681992c8a048a02ac6bb007e020404381ad08f204c403686a31d7a000c0118051204e115415495ff1bf62bac7144051807e0204043827d00da02d475e80090bda001c35d833900160f741a9961b1ca2068486b80af05261b5c05d843b00e605e44bf400b807e0204043827d009a002c4ed404d807e02043398ebd09ce0044001850f07ae57d4425907310c22e649ae89f715d604c42568e30807f004400189f3007e4d9c27395f520e6218400189f3142e17ec37881aa807f000c4f9801100121aec4eb835304164d9c50b826b09ce14444eb8e5101660cbc7ce9033022d00469ae802313fa2804040808704fa000c4f5800b8d1a3ed442e87f912820b9408d95dc8013000c01186bb001227ac28189fd10e221bc4e480810ce617740288087136e019c0d682110e0211a4500832d1aba1a340ea89d304f63ed411b885f13f609ac12881cf0ee2002c1e883d503390026004800300a2020406f4009809a139c031806509ce016c02685dd07a60154108801100de0024040803e80df000cafb8092802311b435b806f06422b34299868f002217e42d8406f8d6e0204620853319064114a0f406589ce016c026800300c627dc02684e700c609f405a805b00461aec0d684770a06019c17c8a170daa076450695f70d0e0a7c0544063865e187202dc00326ce0212026c04d000603a40118c4300b6140c4e680670e0200ec4e7405b98860c8401d9367153d014601183db010d013604089cc807f01c4564401180e22f4455740038022000c0264011a5e6000e380803f0022000a01fc5e10e02000c62980030102021c273832900460bd418c830d24320cbc01f8a00809b1244011863b0006139c02684d71f0a130c031404d80060ca48148087010200461978a168007124426b8023000601344fe84e70986124431d80111ea101360088f348007139c00884910006130c61a800309ce130c0088491009a1b5c26b8f2a809b000c27384c300221244b0240038006139c28680110922001c4c882111e6a121c50b82eb0dde1f5c3f0885b1f820bec362863f09562792001c4e7000626fc2618011092202244e187011869000e273850d0022124402680870102000c08f8487142e1bbc4318717000e021c0408991023e290c50b40038006139c28680112141000e043808109ce14340088491004653a42438a1710461bbc0ab885d00060c3c13a8709005101362f084e7002209f48148319061e1c04186815722f2285c01fc157063202d400380230212036440640118022139c01f846f10461a5424084e70046) (ReplayFast.packedGroup 6 0x145402c80290cf203143ef8ff506f2473c7eb8449118226dc57f88df136101964df8029136619e403289b1173a2e64009885b009e1c448cb898280cb26cc0148059118226dc23a86bf033e18147e28fc9000e178c630836306dd016634689be809f26fc3468029136623044db83e10d7e01944d8835309f2085c0278c6109b1013e042851500522bbc4d9404380b2010c37d88e30c7654ac027405980861bec471803323d20bf400680e5009f0bf453a40438df6238c0a7804f006647a490c82a10336010c7e580dd019e170c2e684431a75013e0a786fb11c64bb46df819b0afa18ec0cc80cf0592016201bc9f3020601bc01b8c0b00e201cc2888b9117da01169a3816b09be57540274037806e01bc033860b2b2629845c88bed008a17fa037cb0d00de212403b8c0b0c1601d45c8407784260cc46f24075842a4d74039cc0b0a2e01c66058071161a01bc4248f9f0a1101c6019803700e2216c388914b10262ff42178a6080e33e74605406f806e491c5db406983be035a033c33723d200ca009c07100d2004c9ae807315c9004e009935d15ca019c3468ae08027004c33c80a480cf004c9ae8ae500de1bac42d871122962b748cb8a2515c201c403383cb1b0a03a42bc858d0a4a4d7457290cf10ba1fe480180a480e703a428a821480e3004c56c80a526ba2b94038851d0a362b4c074823712921492038cad9014a004c9ae8ae5065e2cba037d35d0bfa2b92034c3cb00cf00cc4d740658a2e13b2031c01f00823aac085801f0082308caff80b680bf148c119400f8082003a02ec01901ee285a000d40d0002038202dc00101a50156000819480a300042bf404f80025552026c0011a89012e000824880930004247404380020c42020c0010e0500fe0008324807b00045c9403b8002285201bc001181100d600089fe805b00044c9402b800227d2014c0011381009600089e68047000450840218002276200fc0010a0900760008bee8033000450c401380022b8a008c0011415002e0008322801301f401540078002142a002c0010195000e03d8001a6821aec004801109ce000400183270096135a001c003006602d42f080110dce008c19a80048003002c0018007000a02bc30285e1006602d400886e10002002401186bb1a9a0fb407c832f00ba39fa005c003000e00140578033016a178400886e70dc200240098d4d02c6002a009c011213a0044001803309ce001c00280af016a178400986e680230024011801d0022258424640118006007410a801100660c6400080090bc2001c01186bb083e181405783ed01e603b41978019031a394400f86d7091a0d7c6a8401f9d4e14540ed401d8022000c002802300661aec2f08605016a10f200cce8f0dae3a32002c001000a1a3400484e7091a145c28880348023000c0008009000a008c273801d0a22042c75e8011005a3a840c8813109ad0046002802309ce000400e85110a2e1a3436b8503002200d2009c0ed281a17840018033016a1b8400480230d76002c1f68613064d002e0018033000e008c1998019061a00da000c00b002600242f08003000e008c35d8033016a0004536801f146a12340ad86a30a1e292430283f9009d007e036800a8003002c0368003000a004c0058009091a0084287801f004a056c0008009000e5084a7c95808003000c019800b0012178400380011a9e00a430280be8053000c01980b500461aec21e8e34804b004c0048003091a001c011808f15ca02bc04f81071f3500860018033000e008c35d8b1b035a04c4010846908f23af43398455065222447f181570f4206443e99421091203f46a6913e803f004c0048003091a00cc05a800b000e008c35d801f02ae056c0478605015e0044b0d8e5103420d4cb018c6105ee1b5c6a680bb076e05e40d4838d28dd007e0098009091a001c01186bb1122023c008961b1ca20d4c36b80bb14f205c4719400b8026002400f800b0632006418c800700463a1c19380e5004a39ba00fc0030066004c0018007004600746358a71043e001c0118013003a0abc0578a7100121aec00f80291ade0d4cb01845d14f20d3a014c003000e008c5b48a3b1f361b5c6a8401f8006001c05780090046586c51d8d4e803b0024246401385160012004c00500120a2c2f080070d76007c014801d2bfe180400980d5007900a601d8009000e000c00f80291b7e008c97789610c0a02bc4a28a3b05ee00440728273045900ee00480070006007c01480230a1e00e4286855d003a4bbc5ca8a711ade02bc55d80e8803b4bb42f0800702621a8caff801d2c6100a6aff8d30803f001475e801f0043008c085401f800a3af400380030012007c0ad889114b1007e00180330052002459280231636001c00285e12bfe042475e960b1a622bd4635801d8c0a02bc009c003006602d401186bb003a10f497f84c704661b5c0bb4009800a0024001868d006600a4003801f1d7a004c513401f800600cc01495ff09ce1a340038023003e004c515401f8a2234c2004c009000a007caff80231a623af4085401fabfe001400380230d1a007c00280210006001c011927b0d1a00cc79781570002007408592ff1d7a05da01ac0070046004c5204021800a1a3400380230012139c08594f3065a17f49678bdb10ba192cac182131a86435c7f18a40803f004c51640098006)) (q (ReplayFast.packedGroup 5 0x5c00f834f01ba025a002c00100da0ccc9b78041008605fc01980cd1b7e001417e8068800b0004027806d06664dbc020804302fe05f40ab92ed25ce00cc06690a32896238c013839b0046001c17081a300920bf407e81b502ea1a7424f863d0eb6258401e80051719001e14f8017008e0374007800d0c7a25846178a3e8003000419988e326ba010402d4001809e00fc9ae80330082139c00a82ab0016000475580550012016c003805107c2580c00c821b042e08d418a84d90026004422e92f0803317941a4824e802b4d740208033002a3aac26b83cb003d005602784e726ba01046798eab007e00cc00c8bcd0382055467980151d55006601982f105de005624980068017010465840098796016a000ccf300023aaa001c0030d82002c014801900b200b42738053006a01140b580210bfa145c197826b1f3a217c430877b0e2a232c03683332b5a42740158271007601042dd85c30986216400683930a3200541748d69089a0022029c00b0052006419784e70a220ccc0294029a6de000a005c00300ba139c01480650a2a015c0058991008a13b44c240578bb60a14273805d00ca145402b8271209d019602e8057000600a4138803700ca2622005c05700060174014800a80cb1fc44b1405d80064dbc001806d09ce01744fb40598052000a02bc06d0005008e011852b1c4e125c7b7405380823d62014d36f043257a4036905d02ae54fc01984870136015c029802880af54fc07d405380ae17f4029859f00b2092c8ea405992e200ea02bca17003203dc27340538bfa1bac42d907126e225c44fe4029806e25c44fb40258bca0262011c3790faa4ba4295401389e2006a008c3eb00ad003e06e80db019e01aa005c991131624cc4c440058fe6215417f4003a6ba139c005803b00321a34009832d00820014001888f10be21743bd87f90052003c35180190bfa361400885e50916008c0298ebd004900a6005803b00321a34447885d0ff2217c3bd85fd0082000c0028013065a02142f280290af23614008857b00461a8424540298d1a06f431f8bda801f15e486a80248017139c014935d0cde004c007804100160a3c032801f00b200bc9388d37092206b44f4884f08d23af43e9813114121222032c00f00160f2c02cc0850026003c005866f00b201742d580770712174c41b89e32aae06f2014c01326ba285c03b88490051016601f804fa6ba003a014d24713c9004e273801326ba270a009c029136619e402c88c1136e0194042851508d612f48e780c31fae031424284490fbe0d647fa837900ce004c2f183e1009e105c4c19421232e110442494771361019e4d98065010a) (q (ReplayFast.packedGroup 3 0xfc6df92ed001a3f2c025400d800e23f4643937300bd00260008033009e001401f800b030e060419c80091b7e4bb413e80dd036a528c97a804d0572012c2738041047e08e40e38c87001a157430086a100724ad416f856f0962008c01b800f0d7e0d6c073400f98d6018c017801c801b17940fb85972bba4f4c8a1947d00362582005c0091b7e4bb49ae8041001603740da81008017002c003902d0afa00c2003c5e5000d002e7e5803100c100262f28dbf25da23640a1902d00c24d74020800781163f840124005800200cc06690a328960ccc02788e326de01b436092ed00824b9c021817d02c6001422e93870542) (ReplayFast.packedGroup 1 0xc02780330002001401f800b0672010400480010066013c002803f0016060413e803f1b7e4bb40068149205a0184003400d89ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33840 : (runProg 6 (evenMask 217) (s33840,get4 s33840 0) p33840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33840 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R Z4882 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7169 u46 46) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4047 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1270 121),(R Z5184 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨(R u57 Z2956 57),(R (R Z7447 u16 16) u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z450,Z4551,Z450,Z450⟩,⟨(R Z1472 u30 30),(R (R Z5548 u106 106) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6562 u30 30),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u120 Z3292 120),(R Z7678 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u79 Z734 79),Z4732,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1788,(R Z5709 u106 106),Z1788,Z1788⟩,⟨Z2680,Z6904,Z2680,Z2680⟩,⟨Z3566,(R (R Z7843 u46 46) u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),(R Z5085 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1982,(R Z5835 u124 124),Z1982,Z1982⟩,⟨(R u120 Z2900 120),(R (R Z7254 u30 30) u111 111),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z249,Z4266,Z249,Z249⟩,⟨Z1326,Z5364,Z1326,Z1326⟩,⟨Z2213,(R Z6322 u16 16),Z2213,Z2213⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7479 u16 16) u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4588 u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1548 u96 96),(R (R Z5569 u112 112) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2426 u15 15),Z6654,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3355,(R (R Z7727 u46 46) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z819 1),(R Z4791 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1818,(R Z5737 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5140,Z1114,Z1114⟩,⟨Z2026,(R Z5867 u124 124),Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z7342 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4402,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1370 91),(R Z5398 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7528 u30 30) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4650 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5661,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2560,Z6734,Z2560,Z2560⟩,⟨Z3422,(R (R Z7760 u30 30) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z901,(R Z4824 u78 78),Z901,Z901⟩,⟨(R u68 Z1859 68),(R Z5763 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7038 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1151 23),(R Z5162 u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u120 Z2066 120),Z6070,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2939 121),(R (R Z7396 u64 64) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R Z4487 u112 112),Z387,Z387⟩,⟨(R u91 Z1392 91),(R Z5529 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6502,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3206,(R (R Z7629 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z621 u15 15),(R Z4698 u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1729,Z5679,Z1729,Z1729⟩,⟨Z2623,(R (R Z6844 u30 30) u46 46),Z2623,Z2623⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩,⟨⟨Z970,(R (R (R Z4861 u78 78) u106 106) u112 112),Z970,Z970⟩,⟨(R u117 Z1905 117),(R (R Z5786 u106 106) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7123,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R Z5814 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2844 117),(R Z7189 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4142,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5191 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2159 u46 46),Z6226,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7451 u16 16) u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z462,(R Z4558 u106 106),Z462,Z462⟩,⟨Z1487,(R Z5552 u112 112),Z1487,Z1487⟩,⟨(R (R Z2399 u78 78) u106 106),Z6594,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3321,(R Z7683 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R Z4759 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5715 u106 106),Z1796,Z1796⟩,⟨(R Z2691 u56 56),(R (R Z6936 u16 16) u30 30),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3585,(R (R Z7849 u46 46) u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1990,(R Z5842 u112 112),Z1990,Z1990⟩,⟨(R u120 Z2904 120),(R Z7284 u111 111),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4282,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1330,(R Z5374 u106 106),Z1330,Z1330⟩,⟨Z2224,(R (R Z6336 u16 16) u46 46),Z2224,Z2224⟩,⟨(R Z3073 u64 64),(R (R Z7484 u16 16) u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4609 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1553,(R Z5574 u124 124),Z1553,Z1553⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6678 u111 111),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3373,(R Z7733 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4796 u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1828 4),Z5746,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z7008 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3629⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,Z5147,Z1119,Z1119⟩,⟨Z2030,(R Z5970 u16 16),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R (R Z7358 u30 30) u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4411 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1375 91),Z5407,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2253,(R Z6446 u64 64),Z2253,Z2253⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7541,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4666 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1680,(R (R Z5665 u106 106) u112 112),Z1680,Z1680⟩,⟨Z2582,(R Z6775 u46 46),Z2582,Z2582⟩,⟨Z3428,(R (R Z7766 u30 30) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z911,(R Z4841 u78 78),Z911,Z911⟩,⟨(R u68 Z1864 68),(R (R Z5768 u106 106) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z7069 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3996 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,Z5166,Z1182,Z1182⟩,⟨Z2083,(R Z6098 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z7418 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4509,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1412 32),Z5533,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2319 u46 46),(R Z6533 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,(R (R Z7648 u30 30) u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z640 79),Z4705,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1741,Z5686,Z1741,Z1741⟩,⟨Z2645,(R Z6855 u64 64),Z2645,Z2645⟩,⟨Z3506,(R (R Z7816 u64 64) u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4867 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5790,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z4896 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R (R Z5820 u112 112) u124 124),Z1970,Z1970⟩,⟨(R u120 Z2892 120),(R (R Z7198 u16 16) u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,Z5332,Z1302,Z1302⟩,⟨Z2189,(R Z6278 u46 46),Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7463 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4569 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1497,Z5558,Z1497,Z1497⟩,⟨Z2404,(R Z6614 u46 46),Z2404,Z2404⟩,⟨Z3331,(R (R Z7693 u30 30) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4765 u78 78) u124 124),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1803,(R Z5722 u124 124),Z1803,Z1803⟩,⟨(R u120 Z2699 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),Z5110,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2007,(R (R Z5851 u112 112) u124 124),Z2007,Z2007⟩,⟨(R u120 Z2908 120),(R (R Z7291 u64 64) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4306,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1334,Z5382,Z1334,Z1334⟩,⟨(R Z2237 u111 111),(R (R Z6348 u16 16) u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3078 u64 64),(R Z7500 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4618,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u23 Z1568 23),Z5579,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6688 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R (R Z7740 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z879,(R Z4815 u78 78),Z879,Z879⟩,⟨(R u4 Z1836 4),(R Z5753 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z7023 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,(R Z5151 u106 106),Z1126,Z1126⟩,⟨(R Z2051 u56 56),(R Z5990 u30 30),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2931 121),(R Z7373 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4415,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1381 91),Z5417,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2264,(R Z6456 u30 30),Z2264,Z2264⟩,⟨Z3196,(R Z7562 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z590 68),(R Z4672 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1698 65),(R Z5670 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R (R Z6792 u16 16) u64 64),Z2602,Z2602⟩,⟨Z3445,(R Z7788 u111 111),Z3445,Z3445⟩⟩,⟨⟨Z916,(R Z4850 u78 78),Z916,Z916⟩,⟨(R u53 Z1877 53),(R (R Z5773 u106 106) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2753,(R (R Z7078 u16 16) u46 46),Z2753,Z2753⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4019 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 Z1224 120),(R Z5173 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),Z6138,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),(R Z7425 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4514 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1423 91),(R Z5539 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2328,(R Z6545 u30 30),Z2328,Z2328⟩,⟨(R Z3235 u64 64),(R Z7659 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4721 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1761,(R Z5695 u124 124),Z1761,Z1761⟩,⟨Z2658,(R Z6873 u64 64),Z2658,Z2658⟩,⟨Z3531,(R (R Z7827 u46 46) u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z987 4),(R Z4871 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z5795,Z1931,Z1931⟩,⟨(R u117 Z2789 117),(R Z7144 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R Z4903 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,Z5827,Z1974,Z1974⟩,⟨(R u120 Z2896 120),(R Z7228 u30 30),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z225,Z4182,Z225,Z225⟩,⟨(R Z1314 u30 30),(R Z5353 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2198,(R Z6306 u16 16),Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R (R Z7470 u16 16) u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,(R (R Z4580 u106 106) u124 124),Z493,Z493⟩,⟨Z1533,Z5564,Z1533,Z1533⟩,⟨Z2412,Z6634,Z2412,Z2412⟩,⟨Z3341,(R Z7708 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4787 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1814,Z5730,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6972 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,Z5129,Z1107,Z1107⟩,⟨Z2016,(R Z5860 u124 124),Z2016,Z2016⟩,⟨(R u57 Z2914 57),(R Z7316 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4388,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1338,Z5389,Z1338,Z1338⟩,⟨(R Z2241 u111 111),Z6370,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7518 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4624 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5586,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6706 u64 64) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R (R Z7747 u30 30) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z888,(R (R Z4819 u78 78) u112 112),Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z5759 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R (R Z7031 u46 46) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1135 23),(R Z5156 u106 106),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2056 u56 56),(R Z6042 u16 16),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2935 121),(R Z7389 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4474 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1388 91),Z5524,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6486,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3201,(R Z7577 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z607,Z4690,Z607,Z607⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨Z2609,(R Z6829 u30 30),Z2609,Z2609⟩,⟨Z3456,(R (R Z7795 u64 64) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z945 91),(R Z4857 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1888 53),(R Z5778 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z7109,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4029 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1253 57),Z5178,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R Z6166 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R (R Z7434 u16 16) u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4542 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5543 u106 106),Z1464,Z1464⟩,⟨(R Z2345 u111 111),(R (R Z6553 u30 30) u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3259,(R Z7672 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4726 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,(R Z5705 u124 124),Z1765,Z1765⟩,⟨Z2666,(R (R Z6880 u46 46) u64 64),Z2666,Z2666⟩,⟨Z3538,(R (R Z7837 u46 46) u111 111),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z5800 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7163 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,(R Z5808 u124 124),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7171 u64 64) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4048 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z5185,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R (R Z7448 u16 16) u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z453,Z4552,Z453,Z453⟩,⟨Z1475,(R Z5549 u106 106),Z1475,Z1475⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z6566 u30 30) u64 64),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7679 u111 111),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4754 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1789,(R (R Z5710 u106 106) u112 112),Z1789,Z1789⟩,⟨Z2681,(R Z6914 u111 111),Z2681,Z2681⟩,⟨Z3569,(R (R Z7845 u46 46) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨Z1984,(R Z5836 u124 124),Z1984,Z1984⟩,⟨(R u120 Z2901 120),(R (R Z7256 u30 30) u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z250,(R Z4274 u106 106),Z250,Z250⟩,⟨Z1327,(R Z5366 u112 112),Z1327,Z1327⟩,⟨Z2217,(R Z6326 u16 16),Z2217,Z2217⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7480 u16 16) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z523,(R Z4593 u112 112),Z523,Z523⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5570 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2459,(R Z6658 u46 46),Z2459,Z2459⟩,⟨Z3357,(R Z7728 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4792 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5741,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z6991 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3864,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,(R Z5141 u112 112),Z1115,Z1115⟩,⟨(R Z2027 u111 111),Z5868,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2921 57),(R Z7343 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4404,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1372 91),(R (R Z5400 u112 112) u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2248,(R Z6409 u30 30),Z2248,Z2248⟩,⟨Z3158,(R (R Z7530 u30 30) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R Z4656 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5662,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2573,(R Z6738 u30 30),Z2573,Z2573⟩,⟨Z3424,(R (R Z7762 u30 30) u64 64),Z3424,Z3424⟩⟩,⟨⟨Z903,(R Z4825 u78 78),Z903,Z903⟩,⟨(R u68 Z1860 68),(R (R Z5765 u106 106) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z7049 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1153 23),Z5163,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u120 Z2068 120),Z6082,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2940 121),(R (R Z7407 u16 16) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),Z5530,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,(R Z6518 u46 46),Z2295,Z2295⟩,⟨Z3207,(R Z7642 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z637 79),Z4701,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1734,(R Z5680 u112 112),Z1734,Z1734⟩,⟨Z2634,(R (R Z6845 u30 30) u111 111),Z2634,Z2634⟩,⟨Z3498,(R Z7811 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4862 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R Z5787 u106 106) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7124 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z4892 u78 78),Z1023,Z1023⟩,⟨Z1966,(R Z5815 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z7191 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4150 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5192,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,(R Z6234 u16 16),Z2160,Z2160⟩,⟨Z2999,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z464,(R (R Z4564 u106 106) u112 112),Z464,Z464⟩,⟨Z1490,Z5554,Z1490,Z1490⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6602,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3323,(R (R Z7684 u46 46) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),(R Z4760 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5716 u106 106),Z1797,Z1797⟩,⟨(R Z2692 u56 56),(R Z6940 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3586,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1098 u30 30),Z5107,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1995,(R (R Z5844 u112 112) u124 124),Z1995,Z1995⟩,⟨(R u120 Z2905 120),(R Z7286 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4290,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1331,(R (R Z5375 u106 106) u112 112),Z1331,Z1331⟩,⟨Z2230,(R (R Z6338 u16 16) u111 111),Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R (R (R Z7485 u16 16) u46 46) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4610 u124 124),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5575,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6682,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3375,(R Z7736 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z859,(R Z4797 u78 78),Z859,Z859⟩,⟨(R u4 Z1831 4),(R Z5750 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z7015 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1123,(R Z5148 u106 106),Z1123,Z1123⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R (R Z7359 u30 30) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4412 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1376 91),(R Z5409 u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2254,Z6450,Z2254,Z2254⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7557 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4669 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z5666 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R (R Z6783 u16 16) u30 30),Z2585,Z2585⟩,⟨Z3430,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨Z913,(R (R Z4842 u78 78) u112 112),Z913,Z913⟩,⟨Z1865,(R (R Z5769 u106 106) u112 112),Z1865,Z1865⟩,⟨(R u117 Z2750 117),(R Z7071 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4013 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5169 u124 124),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u57 Z2086 57),(R Z6100 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R (R Z7419 u16 16) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1413 32),Z5534,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2320 u46 46),(R Z6537 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3232 u64 64),(R (R Z7649 u30 30) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4706,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1744,(R (R Z5690 u112 112) u124 124),Z1744,Z1744⟩,⟨Z2646,Z6858,Z2646,Z2646⟩,⟨Z3527,(R Z7819 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z982 4),(R Z4868 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5791,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),(R (R Z7134 u30 30) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4897 u78 78),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1971,(R Z5821 u112 112),Z1971,Z1971⟩,⟨(R u120 Z2893 120),(R (R Z7199 u16 16) u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4168,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1310 u30 30),(R Z5333 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2194,(R Z6294 u16 16),Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R (R Z7464 u16 16) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4570 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1498,(R Z5559 u112 112),Z1498,Z1498⟩,⟨Z2406,(R Z6618 u111 111),Z2406,Z2406⟩,⟨Z3333,(R (R Z7694 u30 30) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4766 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨(R u120 Z2704 120),(R Z6958 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R Z5112 u124 124),Z1103,Z1103⟩,⟨Z2009,(R Z5852 u112 112),Z2009,Z2009⟩,⟨(R u120 Z2909 120),(R (R Z7297 u16 16) u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨Z1335,(R Z5383 u112 112),Z1335,Z1335⟩,⟨(R Z2238 u111 111),Z6354,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,Z4619,Z546,Z546⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5580,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6694 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7743 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z882,(R (R Z4816 u78 78) u106 106),Z882,Z882⟩,⟨(R u4 Z1837 4),(R (R Z5754 u106 106) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z7026 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R Z5152 u106 106),Z1127,Z1127⟩,⟨(R Z2053 u56 56),Z5998,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2932 121),(R Z7384 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4416,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1384 91),Z5521,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2266,Z6462,Z2266,Z2266⟩,⟨Z3197,(R (R Z7563 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z592 68),(R Z4682 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),(R Z5671 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,(R Z6819 u30 30),Z2606,Z2606⟩,⟨Z3446,(R Z7790 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z917,(R Z4851 u78 78),Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z5774 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R (R Z7081 u16 16) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4022 u78 78) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5175 u112 112) u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),(R Z6154 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2949 57),(R Z7429 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4520,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5540,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2330,(R Z6546 u30 30),Z2330,Z2330⟩,⟨Z3237,Z7662,Z3237,Z3237⟩⟩,⟨⟨Z657,(R Z4722 u124 124),Z657,Z657⟩,⟨(R Z1762 u106 106),Z5697,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,(R Z6874 u46 46),Z2660,Z2660⟩,⟨Z3533,(R (R Z7831 u64 64) u111 111),Z3533,Z3533⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4873 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R Z5796 u112 112),Z1937,Z1937⟩,⟨Z2806,(R Z7148 u46 46),Z2806,Z2806⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),Z5079,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,(R Z5829 u124 124),Z1975,Z1975⟩,⟨(R u120 Z2897 120),(R Z7234 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z228,Z4184,Z228,Z228⟩,⟨Z1316,Z5354,Z1316,Z1316⟩,⟨Z2207,(R (R Z6309 u16 16) u30 30),Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R (R Z7471 u16 16) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4585 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1535,Z5565,Z1535,Z1535⟩,⟨Z2413,(R Z6638 u46 46),Z2413,Z2413⟩,⟨Z3351,(R Z7719 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4788 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1815,Z5731,Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6977,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z5131 u112 112),Z1108,Z1108⟩,⟨Z2022,(R Z5861 u124 124),Z2022,Z2022⟩,⟨(R u57 Z2916 57),(R Z7328 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4394 u112 112),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1339,(R Z5390 u112 112),Z1339,Z1339⟩,⟨Z2242,(R Z6386 u46 46),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7521 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1611 32),(R Z5653 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R (R Z7753 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z895,(R Z4820 u78 78),Z895,Z895⟩,⟨(R u68 Z1853 68),(R Z5760 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1137 23),Z5157,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u120 Z2059 120),Z6046,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2936 121),(R Z7391 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4480,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1389 91),(R Z5525 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6492 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3203,(R (R Z7596 u30 30) u64 64),Z3203,Z3203⟩⟩,⟨⟨Z609,Z4691,Z609,Z609⟩,⟨Z1718,Z5675,Z1718,Z1718⟩,⟨Z2611,(R Z6835 u46 46),Z2611,Z2611⟩,⟨Z3458,Z7803,Z3458,Z3458⟩⟩,⟨⟨(R u91 Z952 91),(R Z4858 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1891 53),(R (R Z5780 u106 106) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),(R Z7114 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3716⟩⟩,⟨⟨⟨Z175,(R Z4032 u78 78),Z175,Z175⟩,⟨(R u57 Z1254 57),(R Z5180 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R Z6174 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R (R Z7440 u16 16) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5544 u106 106) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,(R (R Z6554 u30 30) u46 46),Z2346,Z2346⟩,⟨(R Z3260 u111 111),Z7673,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4727 u124 124),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1776,(R Z5706 u124 124),Z1776,Z1776⟩,⟨Z2668,(R (R Z6882 u64 64) u111 111),Z2668,Z2668⟩,⟨Z3540,(R Z7838 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4878 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1951,(R Z5801 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R Z7164 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z4886 u78 78) u112 112) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1961,Z5809,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7184 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z193 1),Z4126,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5186,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2157 u46 46),Z6214,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z459,(R Z4554 u106 106),Z459,Z459⟩,⟨Z1476,(R Z5550 u106 106),Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z6568 u30 30) u64 64),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3317,(R Z7681 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z737 79),(R Z4757 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1790,(R Z5711 u106 106),Z1790,Z1790⟩,⟨(R Z2689 u56 56),(R Z6916 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3570,(R (R Z7847 u64 64) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5103,Z1082,Z1082⟩,⟨Z1985,Z5837,Z1985,Z1985⟩,⟨(R u120 Z2902 120),(R Z7271 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z251,(R Z4275 u106 106),Z251,Z251⟩,⟨Z1328,Z5372,Z1328,Z1328⟩,⟨Z2219,(R Z6330 u16 16),Z2219,Z2219⟩,⟨Z3060,(R (R Z7482 u16 16) u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4595 u112 112),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5571 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6670 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3359,(R (R Z7729 u46 46) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4793 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z5742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,Z5142,Z1116,Z1116⟩,⟨(R Z2028 u111 111),(R Z5872 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2922 57),(R Z7349 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4409 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1373 91),(R Z5401 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2249,Z6418,Z2249,Z2249⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7535 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4662 u112 112) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5663 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6740,Z2576,Z2576⟩,⟨Z3425,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z905,(R (R Z4839 u78 78) u106 106),Z905,Z905⟩,⟨(R u68 Z1862 68),(R Z5766 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7052 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3986 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1154 23),Z5164,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u120 Z2072 120),(R Z6086 u46 46),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2942 121),(R (R Z7410 u16 16) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨(R Z2316 u46 46),Z6526,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3208,(R Z7643 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z638 79),Z4703,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1735,(R Z5684 u124 124),Z1735,Z1735⟩,⟨Z2635,(R (R Z6847 u30 30) u64 64),Z2635,Z2635⟩,⟨Z3500,(R (R Z7812 u46 46) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R Z5788 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7128 u30 30),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4893 u78 78),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1968,Z5816,Z1968,Z1968⟩,⟨(R u120 Z2890 120),(R Z7194 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4156,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z5330 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R Z6253 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),(R (R Z7457 u16 16) u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z469,(R Z4566 u106 106),Z469,Z469⟩,⟨Z1495,(R Z5556 u124 124),Z1495,Z1495⟩,⟨Z2402,Z6606,Z2402,Z2402⟩,⟨Z3325,(R (R Z7686 u64 64) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4761 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,Z5717,Z1799,Z1799⟩,⟨(R u120 Z2693 120),(R Z6941 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3587,(R (R Z7851 u46 46) u64 64),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,(R Z5108 u112 112),Z1099,Z1099⟩,⟨Z1998,(R Z5846 u112 112),Z1998,Z1998⟩,⟨(R u120 Z2906 120),(R (R Z7287 u46 46) u111 111),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z277,(R Z4302 u124 124),Z277,Z277⟩,⟨Z1332,(R (R Z5379 u106 106) u124 124),Z1332,Z1332⟩,⟨Z2235,(R Z6342 u16 16),Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R (R (R Z7487 u16 16) u64 64) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4612 u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1557 32),Z5576,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6685 u64 64),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3376,(R (R Z7737 u30 30) u46 46),Z3376,Z3376⟩⟩,⟨⟨Z864,(R Z4798 u78 78),Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z5751 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2734 53),(R Z7018 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1124,(R Z5149 u106 106),Z1124,Z1124⟩,⟨Z2035,Z5981,Z2035,Z2035⟩,⟨(R u57 Z2929 57),(R (R Z7361 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4413,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1378 91),Z5411,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2255,(R Z6453 u30 30),Z2255,Z2255⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7560 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4670 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R Z5667 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,(R Z6787 u16 16),Z2600,Z2600⟩,⟨Z3441,(R (R Z7768 u30 30) u64 64),Z3441,Z3441⟩⟩,⟨⟨Z914,(R (R Z4846 u78 78) u124 124),Z914,Z914⟩,⟨Z1871,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R (R Z7072 u16 16) u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4015 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5171,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u57 Z2089 57),(R Z6110 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,(R (R Z7422 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),Z4511,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u27 27),(R Z5535 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2321,(R Z6538 u30 30),Z2321,Z2321⟩,⟨(R Z3233 u64 64),(R (R Z7651 u30 30) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z644,Z4707,Z644,Z644⟩,⟨Z1750,(R Z5691 u112 112),Z1750,Z1750⟩,⟨Z2647,(R Z6859 u46 46),Z2647,Z2647⟩,⟨Z3528,(R Z7822 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4869 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R Z5793 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z4901 u78 78) u124 124),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1972,(R Z5822 u112 112),Z1972,Z1972⟩,⟨(R u120 Z2894 120),(R Z7214 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4170,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1311 u30 30),Z5335,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2195,(R Z6298 u16 16),Z2195,Z2195⟩,⟨(R u57 Z3011 57),(R (R Z7467 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4578 u106 106) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1499,Z5561,Z1499,Z1499⟩,⟨Z2407,Z6622,Z2407,Z2407⟩,⟨Z3337,(R (R Z7696 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4767 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨(R u120 Z2705 120),(R Z6968 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,Z5114,Z1104,Z1104⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u120 Z2910 120),(R (R Z7303 u16 16) u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u23 Z291 23),Z4312,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1336,(R Z5387 u124 124),Z1336,Z1336⟩,⟨Z2239,(R Z6361 u30 30),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7503,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1592 91),(R Z5584 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,(R (R Z7744 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨Z885,(R Z4817 u78 78),Z885,Z885⟩,⟨(R u4 Z1838 4),(R Z5756 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7028 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,(R (R Z5154 u106 106) u124 124),Z1128,Z1128⟩,⟨(R Z2054 u56 56),(R Z6014 u46 46),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2933 121),(R Z7387 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4418,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1386 91),(R Z5522 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2267,(R Z6478 u46 46),Z2267,Z2267⟩,⟨Z3199,(R (R Z7565 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z595,(R Z4683 u124 124),Z595,Z595⟩,⟨(R u65 Z1703 65),Z5672,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z6825 u46 46),Z2607,Z2607⟩,⟨Z3451,(R (R Z7791 u46 46) u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u23 Z930 23),(R (R Z4852 u78 78) u112 112),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u53 Z1881 53),(R (R Z5776 u106 106) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2759 53),(R Z7085 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4024 u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R Z5176 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6162,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R (R Z7430 u16 16) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4526 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5541,Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z6549 u30 30),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3244,(R Z7666 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4723 u124 124),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z5700,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,(R Z6877 u64 64),Z2661,Z2661⟩,⟨Z3534,(R Z7834 u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z990 4),(R Z4874 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z5797 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7159 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5081 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,Z5830,Z1976,Z1976⟩,⟨(R u120 Z2898 120),(R Z7237 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z242,Z4186,Z242,Z242⟩,⟨Z1319,(R Z5356 u112 112),Z1319,Z1319⟩,⟨Z2210,(R (R Z6310 u16 16) u30 30),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7475 u16 16) u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4586 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1544,(R Z5566 u112 112),Z1544,Z1544⟩,⟨Z2415,(R Z6642 u111 111),Z2415,Z2415⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4789 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R (R Z5735 u112 112) u124 124),Z1816,Z1816⟩,⟨(R u53 Z2723 53),(R Z6978 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,Z5137,Z1110,Z1110⟩,⟨(R Z2024 u111 111),Z5862,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2917 57),(R Z7333 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4396 u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨Z2243,Z6394,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7522 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4643,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5654,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6716 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7754 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z897,(R Z4821 u78 78),Z897,Z897⟩,⟨(R u68 Z1854 68),(R (R Z5761 u106 106) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1146 23),(R Z5158 u112 112),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R u121 Z2937 121),(R (R Z7392 u46 46) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4485 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1390 91),Z5526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6493 u30 30),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3204,(R Z7602 u111 111),Z3204,Z3204⟩⟩,⟨⟨Z619,Z4692,Z619,Z619⟩,⟨Z1720,(R Z5677 u124 124),Z1720,Z1720⟩,⟨Z2613,(R Z6839 u30 30),Z2613,Z2613⟩,⟨Z3488,Z7806,Z3488,Z3488⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4859 u78 78) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),(R Z5781 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R Z7117 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4038 u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5181,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),(R (R Z7443 u16 16) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5545 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2347 u111 111),(R (R Z6557 u30 30) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7674 u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4728 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1782,Z5707,Z1782,Z1782⟩,⟨Z2674,(R Z6897 u46 46),Z2674,Z2674⟩,⟨Z3563,(R (R Z7839 u46 46) u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1952,(R Z5804 u124 124),Z1952,Z1952⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7166 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z5810,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z7188 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4134,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5190 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2158 u46 46),(R Z6222 u111 111),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2981 121),(R (R (R Z7450 u16 16) u30 30) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z461,(R Z4556 u106 106),Z461,Z461⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u112 112),Z6570,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3319,(R (R Z7682 u46 46) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4758 u78 78) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1792,(R (R Z5714 u106 106) u124 124),Z1792,Z1792⟩,⟨Z2690,(R Z6928 u46 46),Z2690,Z2690⟩,⟨Z3581,(R Z7848 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R Z5105 u106 106),Z1088,Z1088⟩,⟨Z1986,(R (R Z5840 u112 112) u124 124),Z1986,Z1986⟩,⟨(R u120 Z2903 120),(R Z7277 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z264,Z4280,Z264,Z264⟩,⟨Z1329,(R Z5373 u106 106),Z1329,Z1329⟩,⟨Z2223,(R (R Z6334 u16 16) u46 46),Z2223,Z2223⟩,⟨Z3072,(R (R (R Z7483 u16 16) u46 46) u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z526 79),(R Z4596 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5572,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2476 u16 16) u46 46),(R Z6674 u46 46),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3372,(R (R Z7731 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4794 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z5745,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z7006 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3627⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,Z5146,Z1117,Z1117⟩,⟨(R Z2029 u111 111),(R Z5914 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2926 57),(R Z7357 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4410 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1374 91),(R Z5402 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2252,Z6442,Z2252,Z2252⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7538 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4664 u112 112) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1672 1),(R Z5664 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6760 u46 46),Z2581,Z2581⟩,⟨Z3427,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z908,(R Z4840 u78 78),Z908,Z908⟩,⟨(R u68 Z1863 68),(R Z5767 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R Z7064 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3988 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1155 23),(R Z5165 u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2078 u112 112),Z6094,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),(R (R Z7413 u16 16) u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),(R Z5532 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u46 46),(R Z6530 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,(R Z7647 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z639 79),Z4704,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1736,Z5685,Z1736,Z1736⟩,⟨Z2639,(R Z6852 u46 46),Z2639,Z2639⟩,⟨Z3505,(R (R Z7814 u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4866 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R Z5789 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),(R Z7132 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1030 53),(R (R Z4895 u78 78) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1969,(R Z5817 u112 112),Z1969,Z1969⟩,⟨(R u120 Z2891 120),(R Z7197 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4162 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z5331,Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6262,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z7460 u16 16) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4568 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1496,Z5557,Z1496,Z1496⟩,⟨Z2403,Z6610,Z2403,Z2403⟩,⟨Z3327,(R Z7691 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R Z4762 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1802,(R Z5718 u112 112),Z1802,Z1802⟩,⟨(R u120 Z2698 120),(R (R Z6942 u16 16) u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3589,(R (R Z7852 u64 64) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),Z5109,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2004,(R (R Z5850 u112 112) u124 124),Z2004,Z2004⟩,⟨(R u120 Z2907 120),(R (R Z7289 u46 46) u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4303 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1333,(R Z5381 u106 106),Z1333,Z1333⟩,⟨(R Z2236 u111 111),(R (R Z6346 u16 16) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3077 u64 64),(R (R Z7488 u16 16) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4616,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5578 u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6686 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3382,(R Z7739 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z871,(R Z4814 u78 78),Z871,Z871⟩,⟨(R u4 Z1834 4),Z5752,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R Z7021 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R (R Z5150 u106 106) u112 112),Z1125,Z1125⟩,⟨Z2045,(R Z5989 u30 30),Z2045,Z2045⟩,⟨(R u121 Z2930 121),(R Z7366 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1379 91),(R Z5416 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2256,(R Z6454 u30 30),Z2256,Z2256⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7561 u46 46) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4671 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1694 65),(R (R Z5669 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,(R (R Z6789 u16 16) u46 46),Z2601,Z2601⟩,⟨Z3443,(R Z7787 u46 46),Z3443,Z3443⟩⟩,⟨⟨Z915,(R Z4848 u78 78),Z915,Z915⟩,⟨(R u53 Z1874 53),(R (R Z5772 u106 106) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R Z7077 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4017 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u120 Z1221 120),(R Z5172 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2095 57),(R Z6129 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R (R Z7424 u16 16) u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4512,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1422 91),Z5537,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2326,(R Z6541 u30 30),Z2326,Z2326⟩,⟨(R Z3234 u64 64),(R Z7657 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z645,Z4708,Z645,Z645⟩,⟨(R Z1760 u106 106),(R Z5692 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,(R Z6870 u46 46),Z2649,Z2649⟩,⟨Z3530,(R Z7826 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z986 4),(R Z4870 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z5794,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z7141 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,Z5826,Z1973,Z1973⟩,⟨(R u120 Z2895 120),(R Z7226 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4178 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1313 u30 30),Z5339,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2196,(R Z6302 u16 16),Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z7469 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4579 u106 106) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1531,(R Z5563 u124 124),Z1531,Z1531⟩,⟨Z2409,(R Z6626 u64 64),Z2409,Z2409⟩,⟨Z3339,(R Z7704 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4785 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1813,(R Z5725 u112 112),Z1813,Z1813⟩,⟨(R Z2716 u124 124),(R Z6970 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z5128 u106 106),Z1105,Z1105⟩,⟨Z2013,Z5856,Z2013,Z2013⟩,⟨(R u120 Z2911 120),(R (R Z7306 u16 16) u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4382 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1337,Z5388,Z1337,Z1337⟩,⟨(R Z2240 u111 111),(R Z6362 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4622 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u79 Z1595 79),(R Z5585 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3390,(R (R Z7745 u30 30) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4818 u78 78),Z887,Z887⟩,⟨(R u68 Z1848 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z7030 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1134 23),(R Z5155 u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2055 u56 56),(R Z6026 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2934 121),(R Z7388 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4420,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1387 91),Z5523,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6480 u46 46),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3200,(R Z7575 u111 111),Z3200,Z3200⟩⟩,⟨⟨Z599,Z4689,Z599,Z599⟩,⟨Z1706,(R Z5673 u112 112),Z1706,Z1706⟩,⟨Z2608,(R Z6828 u64 64),Z2608,Z2608⟩,⟨Z3452,(R (R Z7793 u46 46) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4856 u78 78) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1885 53),(R Z5777 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R Z7108 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4026 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z5177 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z6165 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4528 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R Z5542 u106 106),Z1459,Z1459⟩,⟨(R Z2344 u111 111),(R Z6550 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3258 u111 111),Z7668,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4724 u124 124),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1764 u106 106),Z5701,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R (R Z6878 u46 46) u111 111),Z2665,Z2665⟩,⟨Z3536,Z7835,Z3536,Z3536⟩⟩,⟨⟨(R u68 Z999 68),(R Z4875 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R (R Z5799 u112 112) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7162 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3801,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z5082,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u120 Z2899 120),(R Z7247 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z248,Z4258,Z248,Z248⟩,⟨Z1325,Z5362,Z1325,Z1325⟩,⟨Z2212,(R Z6318 u16 16),Z2212,Z2212⟩,⟨(R u121 Z3039 121),(R (R Z7478 u16 16) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4587 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5567 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2418,(R Z6650 u64 64),Z2418,Z2418⟩,⟨Z3353,(R Z7723 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R Z4790 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,(R Z5736 u112 112),Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R Z6979 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z5139,Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R Z5866 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2918 57),(R Z7339 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,Z4398,Z334,Z334⟩,⟨(R u91 Z1368 91),(R Z5397 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2245,(R Z6398 u64 64),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7526 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5656 u112 112),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6727 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R (R Z7758 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z899,(R (R Z4823 u78 78) u124 124),Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5762 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R Z7036 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1150 23),Z5159,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u120 Z2062 120),(R Z6061 u30 30),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2938 121),(R (R Z7394 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4486 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1391 91),Z5527,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6494 u30 30),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3205,(R Z7604 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z620 u15 15),(R Z4697 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1724,Z5678,Z1724,Z1724⟩,⟨Z2618,(R Z6843 u30 30),Z2618,Z2618⟩,⟨Z3489,(R Z7807 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4860 u78 78) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1903 117),(R Z5782 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7118 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4046 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),Z5182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),(R Z6193 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2955 57),(R (R Z7444 u16 16) u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z447,Z4550,Z447,Z447⟩,⟨(R Z1471 u30 30),(R Z5546 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2382,(R Z6561 u30 30),Z2382,Z2382⟩,⟨(R Z3263 u111 111),(R Z7677 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z733 79),Z4730,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1787,(R Z5708 u106 106),Z1787,Z1787⟩,⟨Z2675,(R Z6900 u64 64),Z2675,Z2675⟩,⟨Z3564,(R (R Z7841 u64 64) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4881 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,Z5805,Z1954,Z1954⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7167 u46 46) u111 111),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33840 ok33840)
