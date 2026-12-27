import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31804 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195157) (lf 90170020102166) (lf 155653)) (node (lf 88255274378863047984037892) (lf 14227767301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 136351522422836) (lf 1630279) (lf 1630279)) (node (lf 69825364418591) (lf 16845635616) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1646745) (lf 3244369) (lf 114359544709146) (lf 1646745)) (node (lf 97318390292621) (lf 1144050653250650119) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 9150611993433217990732) (lf 52232238784527) (lf 52232238784527)) (node (lf 66527500755045) (lf 16845946950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3408255) (lf 7674737348549831868472) (lf 12013707411)) (node (lf 3959857203) (lf 963886874261880862) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 131955757547606) (lf 5839151123) (lf 5839151123)) (node (lf 16040911055) (lf 8191291194421656813580) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214813709) (lf 117656670355510) (lf 2214813709) (lf 2214813709)) (node (lf 94905178115550791936065562) (lf 8855247898978539700270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287348821) (lf 1130525561790906382) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 122055320911886) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597575) (lf 3227943) (lf 10066821142) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 14362402902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 15033172022) (lf 1646665) (lf 1646665)) (node (lf 6510338081) (lf 1022425978204897318) (lf 6510338081) (lf 6510338081))) (node (node (lf 3020038157) (lf 3391835) (lf 8191291205416773091360) (lf 3020038157)) (node (lf 34637770711055) (lf 954858784151683102) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 117661569302606) (lf 122609439662223) (lf 122609439662223)) (node (lf 909355) (lf 5903597691702104670220) (lf 909355) (lf 909355))) (node (node (lf 954862087049461892) (lf 113258757996574) (lf 13288128572) (lf 954862087049461892)) (node (lf 93091568007182266614972436) (lf 737310) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974708232082422267924) (lf 17046683738) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919390896) (lf 6493929531958414721038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 172045) (lf 963872583899070522) (lf 172045) (lf 172045)) (node (lf 34638576148511) (lf 112161863598126) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709622509769) (lf 124804502716436) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 84672327663636) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3424565) (lf 6125039693076896153626) (lf 1613957)) (node (lf 7046897705) (lf 15033475168) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 8265105217603160948794) (lf 14564335817) (lf 14564335817)) (node (lf 123709555343520) (lf 124806918275128) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 113811198697611) (lf 3539301) (lf 104464611000356) (lf 113811198697611)) (node (lf 131404458745999) (lf 1144013269854748702) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 8486466160781729382484) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 7010438364923710062604) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 11543814188) (lf 108864805060676) (lf 2214797335)) (node (lf 34638441930791) (lf 1144050653250650142) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 9372026979807314968678) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8191075022739054264334) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 1117004866834595916) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819243169) (lf 8855473078959908634670) (lf 12819243169) (lf 12819243169)) (node (lf 9150593986187708924056) (lf 15234940950) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056379) (lf 7674674278363839266836) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335889) (lf 3178821) (lf 96767358402586) (lf 335889)) (node (lf 12550774955) (lf 1080990363332509798) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 8265069198701746569292) (lf 114912724082885) (lf 114912724082885)) (node (lf 1099008066820260004) (lf 1022431477373730878) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5436219409) (lf 3391859) (lf 855780690384879664) (lf 5436219409)) (node (lf 97318524526737) (lf 1080966172666970142) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353741) (lf 9150666041026793046100) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 11678031918) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 113261241024556) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415303) (lf 1022421578413490188) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 855761998687207438) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164884619280) (lf 13825064965) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 113261777895476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701915) (lf 15234973722) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 5903651740395191353366) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 7969741119849947774998) (lf 286731)) (node (lf 125905692598437) (lf 1144030862511161428) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1116994970222805046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025162959) (lf 1022421580024102948) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1812062219) (lf 3359063) (lf 10335617050) (lf 1812062219)) (node (lf 130304007577741) (lf 17046757502) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 9150621000632472748108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454243881) (lf 15235416144) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161207443) (lf 3539327) (lf 114361557975096) (lf 14161207443)) (node (lf 12148170899) (lf 117653784674334) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1035951066443415642) (lf 14295916739) (lf 14295916739)) (node (lf 16040714415) (lf 9396092940) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093861909) (lf 126452763508790) (lf 4093861909) (lf 4093861909)) (node (lf 105015911211163) (lf 927837185984872494) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882121) (lf 1022399588717477908) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 6789077440436839301140) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335443) (lf 3440941) (lf 8191210135125922136086) (lf 1335443)) (node (lf 1035923583082487942) (lf 131950455947354) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 1117019159478976566) (lf 7047028807) (lf 7047028807)) (node (lf 6510288929) (lf 124805710676006) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552835723) (lf 3539291) (lf 122056528871456) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 1035923578652311582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 13825163342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 109412288176133264657432618) (lf 5682263784414951669772) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 47832447049751) (lf 125353386082334) (lf 14898937916) (lf 47832447049751)) (node (lf 99517816152213) (lf 1080987063388209182) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 8855473106447699329120) (lf 134704738771141) (lf 134704738771141)) (node (lf 974965) (lf 8191029986742780477454) (lf 974965) (lf 974965))) (node (node (lf 18144022454287) (lf 1080966174210916410) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705567) (lf 116559910174766) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622493385) (lf 1022407285433204758) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775325369) (lf 8191075026037589147668) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 319495) (lf 3473719) (lf 7674566195271317061658) (lf 319495)) (node (lf 11879653541) (lf 1035953267547095140) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1116994970223067194) (lf 6107553867) (lf 6107553867)) (node (lf 1892579) (lf 1022439173552586808) (lf 1892579) (lf 1892579))) (node (node (lf 927837190414786694) (lf 3457383) (lf 828753594928267302) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 123151745204254) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553310987325458780586000) (lf 1035944469373599828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 6125012663782550487052) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410069) (lf 837765197262700590) (lf 122058944790596) (lf 3825410069)) (node (lf 34638307581975) (lf 810742494550982700) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 136355548954736) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 738668411193950222) (lf 2023635) (lf 2023635))) (node (node (lf 52228882882575) (lf 1144026464464650316) (lf 52228882882575) (lf 52228882882575)) (node (lf 12752191648) (lf 136351119769646) (lf 12752191648) (lf 12752191648)) (node (lf 6510305357) (lf 1022408385213284378) (lf 6510305357) (lf 6510305357)) (node (lf 14093884496544902398014) (lf 999880487445430292) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187975) (lf 3342661) (lf 855768595756974106) (lf 1187975)) (node (lf 11745452171) (lf 15435874309) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 7896161338824648720460) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892455) (lf 124807321288766) (lf 1892455) (lf 1892455))) (node (node (lf 14026940559) (lf 3539315) (lf 107763951239216) (lf 14026940559)) (node (lf 11879702673) (lf 927853678659469342) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 139652204838996) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 7010555458514021908492) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 1080962875676033076) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 11543461932) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1022439170599796748) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 7305766415188206534670) (lf 16712114405) (lf 16712114405))) (node (node (lf 1335331) (lf 1144027564110495822) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1035926877187555380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690001951) (lf 1022413883174158368) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 7674539171474529533974) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 96767089967126) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1008923973335646294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 1008919572671742006) (lf 127007486189767) (lf 127007486189767)) (node (lf 123160269340878) (lf 124805576458276) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 13624254603) (lf 3490135) (lf 855771894291857440) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 918828887084204062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 136353133035596) (lf 114912858300559) (lf 114912858300559)) (node (lf 66527500738601) (lf 15235481688) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5704687637) (lf 126452897726469) (lf 936853181466918972) (lf 5704687637)) (node (lf 1482805) (lf 1080981565829988382) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1035953265466703962) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 6124985643284297842702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 499739) (lf 1089590) (lf 499739) (lf 499739)) (node (lf 1126002723126591642) (lf 11677384750) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103971162662587912732344344) (lf 1022408384810631188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 82473304375316) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1089541) (lf 3440943) (lf 8191246163922941165590) (lf 1089541)) (node (lf 3288670247) (lf 1089626) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1144046255204073526) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179345) (lf 1022424879364341808) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828891447050372) (lf 3342687) (lf 747687705076613156) (lf 918828891447050372)) (node (lf 105015240155303) (lf 1144009971319816222) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 123159127523406) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 666609714691473420) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 245765) (lf 936853183077679166) (lf 118207768879251)) (node (lf 134702322458773) (lf 1117018059967332382) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109380) (lf 126459138850916) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974931) (lf 6493947546356924235790) (lf 974931) (lf 974931))) (node (node (lf 34636831121431) (lf 1144016568860000314) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 11677679662) (lf 69823216607263) (lf 69823216607263)) (node (lf 136903762026649) (lf 124804636573718) (lf 136903762026649) (lf 136903762026649)) (node (lf 1121531563521802424) (lf 90169885884436) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1368199) (lf 3359035) (lf 87971265249306) (lf 1368199)) (node (lf 1400875) (lf 1117018060839911524) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 125356808634426) (lf 13893198019) (lf 13893198019)) (node (lf 57731139018789) (lf 124807320944700) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731791) (lf 3457387) (lf 11140562982) (lf 2214731791)) (node (lf 62125695688749) (lf 442398) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 8855464092651374805076) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315693613) (lf 693631315408535564) (lf 7315693613) (lf 7315693613))) (node (node (lf 5973155865) (lf 963865986829303854) (lf 13288407110) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 837764092583657516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 1022395190134030348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 7010555459613533536270) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572614550798350) (lf 113258758094926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1597507) (lf 954862082686631988) (lf 1597507) (lf 1597507)) (node (lf 745549) (lf 1022421579353014298) (lf 745549) (lf 745549)) (node (lf 140203773386943) (lf 107762072190996) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1187973) (lf 3260743) (lf 7674701303260138422298) (lf 1187973)) (node (lf 33538393350181) (lf 16107044869) (lf 33538393350181) (lf 33538393350181)) (node (lf 936861435992506508) (lf 116561923440716) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 108203214782563297027211302) (lf 124807723941956) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879587985) (lf 3424633) (lf 122057602613296) (lf 11879587985)) (node (lf 132503030833321) (lf 963883575726948382) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 14362034262) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523735119) (lf 855760899175579660) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 1144013269854748677) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 9371981911925203976236) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 1022399588314824718) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013838499) (lf 1008922873689800788) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 8486529193584326639668) (lf 117111747322053) (lf 117111747322053)) (node (lf 52232909938767) (lf 1022424878290599968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 720658407778156566) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 855766396733718550) (lf 1597573)) (node (lf 56628540203047) (lf 1035945571099918422) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1117010363385823286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139652943757518) (lf 1022418281623388198) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 11476885643) (lf 3227993) (lf 7969849211738563002400) (lf 11476885643)) (node (lf 1433647) (lf 11543085086) (lf 1433647) (lf 1433647)) (node (lf 131406606508239) (lf 963883575995449422) (lf 131406606508239) (lf 131406606508239)) (node (lf 893003) (lf 16846143582) (lf 893003) (lf 893003))) (node (node (lf 117110136283283) (lf 95666437472286) (lf 12751192124) (lf 117110136283283)) (node (lf 31339638464533) (lf 123151745499166) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385285) (lf 16107044954) (lf 5973385285) (lf 5973385285)) (node (lf 132507191877809) (lf 81373390077966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093911053) (lf 139647037456438) (lf 4093911053) (lf 4093911053)) (node (lf 4094124077) (lf 102266258800686) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509781) (lf 1022425976996937748) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050661371723990) (lf 693635710502256660) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 565253) (lf 3178801) (lf 114359276273686) (lf 565253)) (node (lf 3825541157) (lf 1026943867054456839) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 112162668904506) (lf 14027399367) (lf 14027399367)) (node (lf 123709958062288) (lf 124806381764656) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 81604190059559036492267526) (lf 3391845) (lf 101166076067876) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 1008905279020367902) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 136353267253326) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958091) (lf 81373255860236) (lf 1958091) (lf 1958091))) (node (node (lf 117657945956486) (lf 810742499852582956) (lf 122058542137406) (lf 117657945956486)) (node (lf 9002839869819446395028) (lf 15435874334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 136354743648356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395718072385586) (lf 84671925010446) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030448159) (lf 1026932874287022156) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866543) (lf 8486529190285791756334) (lf 140200551866543) (lf 140200551866543)) (node (lf 8265118743802991411352) (lf 1022435872735952918) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1040507) (lf 7010555462912068419604) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335879) (lf 3506491) (lf 8191102050933888303130) (lf 335879)) (node (lf 3959775267) (lf 15301910628) (lf 3959775267) (lf 3959775267)) (node (lf 5436448837) (lf 9372026955618059157562) (lf 5436448837) (lf 5436448837)) (node (lf 107598678058756990325784612) (lf 15234564156) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 3288473613) (lf 3441009) (lf 114360350015526) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 963872580610506782) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573265) (lf 8855473099850629562452) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177901) (lf 8191075021639542636556) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877015) (lf 1080959575597105157) (lf 122060286967896) (lf 14563877015)) (node (lf 66524279136297) (lf 9371783753541599313964) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441748119) (lf 1022405085738827788) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 7674674275065304383502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6509830175) (lf 1080977169192976462) (lf 6509830175) (lf 6509830175)) (node (lf 13624713411) (lf 102266661453876) (lf 13624713411) (lf 13624713411)) (node (lf 696397) (lf 1022435873004388378) (lf 696397) (lf 696397)) (node (lf 1148555359906676926) (lf 114359142055956) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1253521) (lf 3457359) (lf 107762474844186) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 16644087928) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027648652) (lf 13690945612) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1108016365720846502) (lf 1022435875957178438) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3219847) (lf 936849882932019256) (lf 1543675923)) (node (lf 16174686377) (lf 1080977167783411742) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 104463000387596) (lf 17114734831) (lf 17114734831))) (node (node (lf 12483518602) (lf 112159246352438) (lf 12483518602) (lf 12483518602)) (node (lf 33539064487979) (lf 9372062976718496792620) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 8191246159524894654478) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 1035944471588290644) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 8855473082258443518004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 52232909873183) (lf 1022439171941974048) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244303) (lf 8191075027137100775446) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 747680005542428694) (lf 155655)) (node (lf 99517413499043) (lf 14228168788) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 139650057355316) (lf 56630151028807) (lf 56630151028807)) (node (lf 69825364353055) (lf 1022408385884373028) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1646761) (lf 3260753) (lf 118757591285786) (lf 1646761)) (node (lf 95119232770189) (lf 1144050653854679160) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 125358016593996) (lf 43435743043599) (lf 43435743043599)) (node (lf 57731273498697) (lf 1022435876628267088) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3441023) (lf 8191246182614638837816) (lf 14161191059)) (node (lf 3959873587) (lf 116554273030174) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 9372026971011221946454) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093911067) (lf 117656804573238) (lf 4093911067) (lf 4093911067)) (node (lf 94905178124557991190806554) (lf 98967723868206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882133) (lf 124804100063246) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 9530310670) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204363) (lf 3260711) (lf 7305766419586253045782) (lf 1204363)) (node (lf 783718705347707014) (lf 1144031962022789206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 1144037459110920246) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 1022431475763118118) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5167521805) (lf 3440987) (lf 114359947362336) (lf 5167521805)) (node (lf 91276186993368266130636814) (lf 95663551791134) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131406606491791) (lf 9371909873022863589454) (lf 131406606491791) (lf 131406606491791)) (node (lf 811083) (lf 6124958620587021942796) (lf 811083) (lf 811083))) (node (node (lf 954862087250813060) (lf 116557158711326) (lf 13959299132) (lf 954862087250813060)) (node (lf 93091568025196665124454420) (lf 139646433181726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530437) (lf 8486529217773582450784) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919390896) (lf 675618013457858574) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 499733) (lf 102263507599418) (lf 499733) (lf 499733)) (node (lf 69823216705591) (lf 8265069182209072152622) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930391) (lf 15234924564) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 6493974571253223391252) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3522869) (lf 6493974574551758274586) (lf 1105927)) (node (lf 11342766245) (lf 15033171975) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 117660227125306) (lf 1663051) (lf 1663051)) (node (lf 827491) (lf 1022421581366280248) (lf 827491) (lf 827491))) (node (node (lf 783705509597364358) (lf 3359079) (lf 122056797306916) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 102258474139678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 8855401042256591503444) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056363) (lf 7969669056758351577100) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 11543830572) (lf 8191291225207982391364) (lf 3825410071)) (node (lf 34638441930775) (lf 17046683678) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 136354877866086) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 87970459942926) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 13690830853) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416589985) (lf 9150620984139798331438) (lf 12416589985) (lf 12416589985)) (node (lf 6376087579) (lf 1022405086678351898) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598033) (lf 3195205) (lf 828746997858500634) (lf 598033)) (node (lf 11611234443) (lf 1080990363466727526) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 8412643151291691417676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062975421309026468) (lf 1022435875420307518) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731956877) (lf 3424627) (lf 11811651632) (lf 9731956877)) (node (lf 132503030849709) (lf 1116994970222805022) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 131955623329876) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 747674507984289804) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563942553) (lf 11678048302) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 116559775957036) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 999877188910546958) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813465) (lf 13825515598) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 53332690034719) (lf 16845586458) (lf 53332690034719) (lf 53332690034719)) (node (lf 3514795) (lf 6493947550754970746902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 8191102048734865047574) (lf 548875)) (node (lf 125906229469349) (lf 1144030862645379156) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 12482723894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202833862871) (lf 1022425978070679588) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 9597722763) (lf 3408215) (lf 91270202834976) (lf 9597722763)) (node (lf 130303739076749) (lf 783720896249823262) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 9371981929517390020684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66527500754985) (lf 1022439175700070488) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013756563) (lf 9060139013) (lf 118759604551736) (lf 12013756563)) (node (lf 12550824099) (lf 1008923970718318622) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1080987063388209242) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 5534689832924518449166) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 221205) (lf 126452897726518) (lf 221205) (lf 221205)) (node (lf 1126004372998078634) (lf 95663551856686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526426882073) (lf 1022401787740766228) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 7010438369321756573716) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3457325) (lf 855766399552307222) (lf 1597587)) (node (lf 1035923583015338118) (lf 136347495645189) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 15435874358) (lf 5436416069) (lf 5436416069)) (node (lf 6510223393) (lf 15235072038) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552868493) (lf 3244383) (lf 10738270240) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 1080959575597105182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1144027563506221134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 5903624713299868942348) (lf 1958125) (lf 1958125))) (node (node (lf 84022336846697872777953286) (lf 126452897726494) (lf 852028) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 15033171998) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 131956428636256) (lf 119311307415701) (lf 119311307415701)) (node (lf 958547) (lf 82472901722126) (lf 958547) (lf 958547))) (node (node (lf 34636831121435) (lf 12482723845) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638307647519) (lf 117659421818926) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904298930389) (lf 1022408384944848918) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641107641) (lf 87970862596116) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3211577) (lf 7969714100451206758426) (lf 581639)) (node (lf 12416524453) (lf 1035953267681312868) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 12482986042) (lf 13893214411) (lf 13893214411)) (node (lf 1859779) (lf 12348842040) (lf 1859779) (lf 1859779))) (node (node (lf 927837190347636870) (lf 3506535) (lf 7674674288259443916838) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 125351036895262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 14227816532) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194637) (lf 693631312455745548) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 918829990421299246) (lf 114362497499206) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 6862999537914772619308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 9372063014101892137072) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 90169483231246) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431767) (lf 963883578881130574) (lf 52231030431767) (lf 52231030431767)) (node (lf 12752126112) (lf 9372062977818008420398) (lf 12752126112) (lf 12752126112)) (node (lf 794715) (lf 1022413882771505178) (lf 794715) (lf 794715)) (node (lf 14093884496544365527102) (lf 9932603412) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253511) (lf 3162439) (lf 999883785980313626) (lf 1253511)) (node (lf 12550758563) (lf 15436128358) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 8412670172889455689804) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273252903) (lf 16845881406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 3252619) (lf 108863462883376) (lf 10805715085)) (node (lf 16174686383) (lf 963882476215304222) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966728) (lf 1008923970718351446) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735143) (lf 96766418878476) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959676955) (lf 1116991671687872519) (lf 3959676955) (lf 3959676955)) (node (lf 136901614280873) (lf 123156845821996) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068487) (lf 124803965845516) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114389) (lf 8191210130727875624974) (lf 16712114389) (lf 16712114389))) (node (node (lf 2617548835) (lf 963886877416013908) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 1080962874132348980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701903) (lf 1022418281220735008) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 7969687076654419230742) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 828744798835245078) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1026938371710943318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 13825065014) (lf 127008023060679) (lf 127008023060679)) (node (lf 139653010940118) (lf 15235055652) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 10403045515) (lf 3539287) (lf 999887084515196960) (lf 10403045515)) (node (lf 1062946280693907596) (lf 927836086473162782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609573945543) (lf 9372062994310682837068) (lf 122609573945543) (lf 122609573945543)) (node (lf 66528037642281) (lf 16846094424) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840614172431630340) (lf 131950455947269) (lf 972881979022753852) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 1117010363385823262) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 15301640282) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 7010429358823966933006) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214764557) (lf 442375) (lf 2214764557) (lf 2214764557)) (node (lf 9224227823600260169882) (lf 1144009971319881774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 1022413882368851988) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114783975) (lf 5903651739295679725588) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 106501) (lf 3457327) (lf 891795196571336726) (lf 106501)) (node (lf 3825541159) (lf 737287) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 16643981366) (lf 7047094345) (lf 7047094345)) (node (lf 123710025179297) (lf 1022425978875985968) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918828891648401540) (lf 3490145) (lf 96768029491236) (lf 918828891648401540)) (node (lf 97318524477583) (lf 98959670804510) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 9371954909019137376334) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941675) (lf 7010429357724455305228) (lf 1941675) (lf 1941675))) (node (node (lf 83573018345606) (lf 1089566) (lf 114361960628286) (lf 83573018345606)) (node (lf 828761849185206420) (lf 15301640222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972894631594852500) (lf 9371981942711529554020) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974899) (lf 693632411967373326) (lf 974899) (lf 974899))) (node (node (lf 52229017165847) (lf 927853682484691020) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325103) (lf 8855446057362144362542) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930377) (lf 1130507970141470742) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 6789149498030877360148) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1630343) (lf 3391803) (lf 90170288537626) (lf 1630343)) (node (lf 3154485291) (lf 1117018059967332359) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 9371972912422530613306) (lf 13893197963) (lf 13893197963)) (node (lf 107598678076773038304280644) (lf 124807857881148) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473615) (lf 3539307) (lf 7305766428382346068006) (lf 3288473615)) (node (lf 62125695688745) (lf 139646432886814) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 9150611997831264501844) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315497005) (lf 84671790792716) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893333) (lf 1026916381478387758) (lf 118761215164496) (lf 10268893333)) (node (lf 1515577) (lf 11543167020) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1022398488668962828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 96766553096206) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550765582) (lf 1026933973664432206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4765294659) (lf 7822257255745224917044) (lf 4765294659) (lf 4765294659)) (node (lf 6510256205) (lf 1130507970409906202) (lf 6510256205) (lf 6510256205)) (node (lf 1148555360443678942) (lf 8191246162823429537812) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1253509) (lf 3293511) (lf 7969849208440028119066) (lf 1253509)) (node (lf 26941055082509) (lf 16107217008) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8265105227498765598796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143297191) (lf 15235317828) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 3449251) (lf 11812012080) (lf 14027071633)) (node (lf 11879686289) (lf 113255738097694) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906933904) (lf 1144031961552732246) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523735087) (lf 999876089398919180) (lf 8523735087) (lf 8523735087))) (node (node (lf 102264984453258) (lf 1144013270325116980) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 131952938975276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076798002144061571270) (lf 1022401787338113038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 7674728318260832927758) (lf 16443416757) (lf 16443416757))) (node (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 8855464075059188760628) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364451415) (lf 1022425977802244128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 7010483406417541988374) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 891795194289553430) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1080981567373705302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 14362001462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 124805710315558) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3277145) (lf 8191210140623480274976) (lf 13624369291)) (node (lf 34637904994343) (lf 810743593928343582) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945487) (lf 8265105228598277226574) (lf 122609573945487) (lf 122609573945487)) (node (lf 892971) (lf 1859688) (lf 892971) (lf 892971))) (node (node (lf 117110136316053) (lf 8925921310) (lf 13153894460) (lf 117110136316053)) (node (lf 33538661720085) (lf 125351037190174) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385237) (lf 1144046255204073562) (lf 5973385237) (lf 5973385237)) (node (lf 132507057660081) (lf 5682272792713718054926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 270349) (lf 927843786745823290) (lf 270349) (lf 270349)) (node (lf 4094074925) (lf 9371783754641110941742) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 1022431474555158548) (lf 119311441764553) (lf 119311441764553)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 3260721) (lf 118757322850326) (lf 1155205)) (node (lf 7046766629) (lf 1026943869403299936) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 8265069188806141919290) (lf 14564270279) (lf 14564270279)) (node (lf 123709958062240) (lf 15235153968) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 81605370651179753903570950) (lf 3424613) (lf 855774093315112996) (lf 81605370651179753903570950)) (node (lf 105015105904783) (lf 1035926877187244062) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192783) (lf 139651802185806) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 5682272791614206427148) (lf 1958059) (lf 1958059))) (node (node (lf 117657878806662) (lf 94567060127788) (lf 12751536190) (lf 117657878806662)) (node (lf 1098977826827436180) (lf 16107044894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070629994644) (lf 9372063007504822370404) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023669) (lf 6125039686479826386958) (lf 2023669) (lf 2023669))) (node (node (lf 17044242358287) (lf 1035940073407561804) (lf 17044242358287) (lf 17044242358287)) (node (lf 139650796044462) (lf 8855464071760653877294) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150593986187843240088) (lf 1022439171270885398) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1007707) (lf 96766955749396) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598023) (lf 3522875) (lf 91269800181786) (lf 598023)) (node (lf 3959775243) (lf 15301927012) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 136351925076026) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076771388835266596) (lf 1859644) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3457393) (lf 122056931524646) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 102260621656094) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 9150621005030519259220) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 720652913172807692) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780629) (lf 1080959575597105159) (lf 14496366680) (lf 10805780629)) (node (lf 66524279136281) (lf 112161729380396) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 8191183109130111352846) (lf 2007157) (lf 2007157))) (node (node (lf 53328528793625) (lf 1080977169327194190) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161584323) (lf 9371783757939645825076) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1022439171539320858) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 118757188632596) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1384593) (lf 3490127) (lf 8191246166121964421146) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 16643981319) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 1071983720075411622) (lf 1022439174492110918) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 3416479) (lf 12348522552) (lf 1812127763)) (node (lf 16174686353) (lf 1117005965339246622) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 8486529212276024311894) (lf 6107603027) (lf 6107603027)) (node (lf 16175194319) (lf 8191237151226128269324) (lf 16175194319) (lf 16175194319))) (node (node (lf 102264984453258) (lf 113258623778870) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 139649520484396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 124804099702798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 108861181181966) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357437477) (lf 1117009264746889300) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 9371981916323250487348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364451359) (lf 1130525562998865952) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 87970996813846) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548871) (lf 3326229) (lf 7010510428015306260502) (lf 548871)) (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 102260621656118) (lf 56630687948871) (lf 56630687948871)) (node (lf 105784551419033653416149022) (lf 1022418281489170468) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 999883786651680794) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 17046683653) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 9371972922318135263308) (lf 52232104501263) (lf 52232104501263)) (node (lf 57731273498665) (lf 1022439175163199568) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3473791) (lf 108863999754296) (lf 10403111059)) (node (lf 12550840499) (lf 14227767326) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 136353804124246) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 118756651761676) (lf 17114718415) (lf 17114718415))) (node (node (lf 270363) (lf 8926216246) (lf 270363) (lf 270363)) (node (lf 105015911276715) (lf 9371756733043346669614) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348809) (lf 15234875406) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335435) (lf 3309863) (lf 7674701301061115166742) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1144031962157006934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1117018059967332406) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018337) (lf 1022435873809694758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5167751181) (lf 3473755) (lf 8191327234213792120864) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 1008901980485435422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1008919572671840334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811051) (lf 7010402336126691033100) (lf 811051) (lf 811051))) (node (node (lf 1237015) (lf 117656804573214) (lf 999917870841004092) (lf 1237015)) (node (lf 101716973740197) (lf 1026943867054456862) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 8855464099248444571744) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124760752) (lf 7010438366023221690382) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 499725) (lf 102263641817146) (lf 499725) (lf 499725)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 136903762043081) (lf 1022401787874983958) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 720657308266528788) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3408183) (lf 720660606801412122) (lf 122887)) (node (lf 11879653543) (lf 15033491552) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1008908577555562554) (lf 5302231115) (lf 5302231115)) (node (lf 843875) (lf 1022425979412856888) (lf 843875) (lf 843875))) (node (node (lf 927820697673220230) (lf 3408231) (lf 11006705700) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 117653515976734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 9150548947436481200212) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 82472767504396) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 1144008872278605868) (lf 114362363281476) (lf 5972893719)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 6125057700878335901710) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431771) (lf 13691297868) (lf 52231030431771) (lf 52231030431771)) (node (lf 104465954111648) (lf 126455514972206) (lf 104465954111648) (lf 104465954111648)) (node (lf 104576584825607806998102042) (lf 1130491477735243802) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 855765297222090772) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 8191183115727181119514) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1117019160351539302) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 9150512914241415659596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1099004218327990436) (lf 1022439173955239998) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715087) (lf 3473779) (lf 8191210149419573297200) (lf 10805715087)) (node (lf 11879702697) (lf 12482723870) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 136353669906516) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 7010510422517748121612) (lf 8523751535) (lf 8523751535))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 117659287601196) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564533) (lf 78072305385486) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813457) (lf 13825531982) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 8855401024664405458996) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690001999) (lf 1022407286104293408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 693636810013884438) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 91269531746326) (lf 286739)) (node (lf 125906229502117) (lf 117656670388310) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1144016568389681206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202833862863) (lf 1022431475628900388) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 10403029131) (lf 3424599) (lf 96767761055776) (lf 10403029131)) (node (lf 792728653582860428) (lf 810742494416699422) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300615) (lf 9150666036628746534988) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528037642341) (lf 124809066119256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 113258757996549) (lf 122058139484216) (lf 14161240211)) (node (lf 12550824083) (lf 1026938369496236062) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 15033172058) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 5682263785514463297550) (lf 1974385) (lf 1974385))) (node (node (lf 4093861901) (lf 131950455947318) (lf 4093861901) (lf 4093861901)) (node (lf 1126004372998078618) (lf 1008901980485500974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526963769429) (lf 1022405086275698708) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114800375) (lf 7969669061156398088212) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597603) (lf 3359023) (lf 104463671476246) (lf 1597603)) (node (lf 1384489) (lf 136348368306266) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1144040757645852726) (lf 5973286981) (lf 5973286981)) (node (lf 53332287299617) (lf 16845684774) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 774698310208405636) (lf 3277151) (lf 747687702123823140) (lf 774698310208405636)) (node (lf 97318524510375) (lf 1116988373152940062) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 8486511193479468286030) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731))) (node (node (lf 84023517438318590189256710) (lf 131950455947294) (lf 891817186803892286) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 1144037459110920222) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 136354475212896) (lf 134704738771093) (lf 134704738771093)) (node (lf 958515) (lf 5903651735997144842254) (lf 958515) (lf 958515))) (node (node (lf 52229017165851) (lf 12483338298) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216672815) (lf 1008901980485795886) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709622493337) (lf 1022413882503069718) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905708437720) (lf 738671706776043540) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1171591) (lf 3277113) (lf 8191075029336124031002) (lf 1171591)) (node (lf 12416589993) (lf 1080989263820882020) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 123157785346106) (lf 13758980291) (lf 13758980291)) (node (lf 1859747) (lf 15235219512) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3260777) (lf 101166210285606) (lf 1187857)) (node (lf 8781505959233624260750) (lf 126450682740766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573325) (lf 123159530176596) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194605) (lf 7010456379322219577356) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825475609) (lf 927837189676056622) (lf 118760544075846) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 98967589650476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 139654083887216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 7010510423617259749390) (lf 2056419) (lf 2056419))) (node (node (lf 52231030431759) (lf 963883579015348302) (lf 52231030431759) (lf 52231030431759)) (node (lf 104465954111648) (lf 139649654702126) (lf 104465954111648) (lf 104465954111648)) (node (lf 6107603021) (lf 1022418280818081818) (lf 6107603021) (lf 6107603021)) (node (lf 115457101795695841518534718) (lf 8191210134026410508308) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384583) (lf 3211591) (lf 10335256602) (lf 1384583)) (node (lf 12550758539) (lf 15436144742) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 8486457149184428113996) (lf 130305886822541) (lf 130305886822541)) (node (lf 108203214782563847118798918) (lf 1022425980218163268) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3375481) (lf 114361021104176) (lf 11879456909)) (node (lf 132503030849681) (lf 1008918473160097822) (lf 132503030849681) (lf 132503030849681)) (node (lf 8265082710607389065360) (lf 1035945568885227606) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 828739301277106188) (lf 7449927759) (lf 7449927759))) (node (node (lf 6107160603) (lf 12080021509) (lf 6107160603) (lf 6107160603)) (node (lf 136901614280857) (lf 125355869110316) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976533143) (lf 15234859020) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 855762001505796110) (lf 16712114357) (lf 16712114357))) (node (node (lf 11208532131) (lf 963886877550231636) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 12080332852) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689936415) (lf 124805307662368) (lf 53332689936415) (lf 53332689936415)) (node (lf 3227913) (lf 8191048005539336503318) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 7674674279463350894614) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1026938369496236039) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1144027563506122806) (lf 127008023109831) (lf 127008023109831)) (node (lf 139653010940110) (lf 16845668388) (lf 139653010940110) (lf 139653010940110))) (node (node (lf 11476787339) (lf 3178841) (lf 10737909792) (lf 11476787339)) (node (lf 1062944631225090188) (lf 1008900880973791262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967751) (lf 7896161339924160348238) (lf 131405666967751) (lf 131405666967751)) (node (lf 108807751456828358694338600) (lf 124809468772446) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 99516071190675) (lf 136348368306183) (lf 999903577189630012) (lf 99516071190675)) (node (lf 33538930286629) (lf 14362001438) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 1080990361923141722) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488510992432) (lf 8191020979543525720078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4093911061) (lf 1105974) (lf 4093911061) (lf 4093911061)) (node (lf 33539064504365) (lf 8264979110216524578862) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584074776) (lf 1022418280415428628) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 6493947549655459119124) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 172037) (lf 3506479) (lf 108861718052886) (lf 172037)) (node (lf 7046766631) (lf 1106010) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1144050653250650166) (lf 7047159881) (lf 7047159881)) (node (lf 123710025113761) (lf 1022431476434206768) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1171471) (lf 3514795) (lf 828752495416639524) (lf 1171471)) (node (lf 131403519221927) (lf 837768490630152222) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 126457662455886) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115))) (node (node (lf 963853893275631750) (lf 245767) (lf 8191327250706466537534) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 1144039658134208542) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070630109332) (lf 131956697071716) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 811059) (lf 7010456380421731205134) (lf 811059) (lf 811059))) (node (node (lf 34636831121423) (lf 963882479503720524) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 123156980039726) (lf 17114325179) (lf 17114325179)) (node (lf 136904298930329) (lf 1022425977131155478) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708208312) (lf 7010510426915794632724) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 139271) (lf 3440955) (lf 747682204565684250) (lf 139271)) (node (lf 3959791659) (lf 1117018060974129252) (lf 3959791659) (lf 3959791659)) (node (lf 927853687049044106) (lf 126456320278586) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 107598678076773038304280612) (lf 124808529051708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957263) (lf 3285391) (lf 7674701309857208188966) (lf 5435957263)) (node (lf 62125695688721) (lf 918836583665713182) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595529) (lf 125358553464916) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177957) (lf 720652910220017676) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805780631) (lf 1035923580733145134) (lf 122059750096976) (lf 10805780631)) (node (lf 31339772813353) (lf 837764094731173932) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110882003) (lf 1022399588180606988) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 7010591488410552565774) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572064459407374) (lf 1026933973798649934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5570601027) (lf 7896044232040197341236) (lf 5570601027) (lf 5570601027)) (node (lf 794709) (lf 1022425977399590938) (lf 794709) (lf 794709)) (node (lf 1148555360443678910) (lf 108861583835156) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384581) (lf 3342663) (lf 8191210137324945391642) (lf 1384581)) (node (lf 33538393350157) (lf 16107233392) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697804) (lf 8486466156383682871372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 135805189808295) (lf 16845930564) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 3473785) (lf 855785088431390776) (lf 14027202705)) (node (lf 16174686381) (lf 1008919572671741982) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609772716176) (lf 8855446079352376918102) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449731119) (lf 9395732492) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403070090) (lf 102263507337270) (lf 10403070090) (lf 10403070090)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 1130488178395004942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027413064843444) (lf 8191237152325639897102) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12013854883) (lf 1026937269984591879) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 125356405981236) (lf 125908377215173) (lf 125908377215173)) (node (lf 52232909938719) (lf 1022431475360464928) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 972859988790181910) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 123151745499190) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338137) (lf 1022421580158320678) (lf 6510338137) (lf 6510338137))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 104464342564896) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 95661135872030) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 8412679181188222074958) (lf 131405666967695) (lf 131405666967695)) (node (lf 909411) (lf 2056296) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 102263507337246) (lf 972886377069330492) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 131948912263198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 16643981402) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990160) (lf 5903633721598635327502) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 499745) (lf 954865384510095418) (lf 499745) (lf 499745)) (node (lf 1564735) (lf 7600977388355065577518) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1022435872601735188) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528305946681) (lf 8191048004439824875540) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1220741) (lf 3309873) (lf 122055857782806) (lf 1220741)) (node (lf 3825606697) (lf 1035951068658057312) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 113262180548666) (lf 14027399365) (lf 14027399365)) (node (lf 123709957996704) (lf 16845766704) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81605370723245044590043142) (lf 3457381) (lf 936838887815741476) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 1080962874132037662) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 963886874530332756) (lf 53331750412305) (lf 53331750412305)) (node (lf 1859787) (lf 5903633720499123699724) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 94566926204972) (lf 7674737355146901635140) (lf 1253401)) (node (lf 1098979476296204436) (lf 1144046255204073502) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 139653278580836) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 720654009731645454) (lf 2056437) (lf 2056437))) (node (node (lf 34636696870935) (lf 1035940073541779532) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819308721) (lf 9150611976940543574062) (lf 12819308721) (lf 12819308721)) (node (lf 9150562459341049888920) (lf 124804636934166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1007675) (lf 828743699323617300) (lf 1007675) (lf 1007675)))) (node (node (node (lf 139269) (lf 3350935) (lf 792718200839471130) (lf 139269)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 5436448781) (lf 9372062984415078187066) (lf 5436448781) (lf 5436448781)) (node (lf 134705543946405) (lf 2056252) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 3288604689) (lf 3482023) (lf 11140923430) (lf 3288604689)) (node (lf 97318524526761) (lf 1008908577555300382) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 126458065109076) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676909) (lf 87970325725196) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393365) (lf 1080959577141149742) (lf 14899019870) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 8265069181109560524844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 828740403741523982) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793617) (lf 1117005965339246599) (lf 53328528793617) (lf 53328528793617)) (node (lf 13624729795) (lf 112162266251316) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162371) (lf 122055723565076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3178833) (lf 108861986488346) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 16644104312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784583) (lf 8486529206778466173004) (lf 52232238784583) (lf 52232238784583)) (node (lf 9076870067985174806694) (lf 124807858159686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 3359103) (lf 7674701319752812838968) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 13825064990) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 125358687682646) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 107761535320076) (lf 16175194287) (lf 16175194287))) (node (node (lf 102264984453258) (lf 113258757996598) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665754) (lf 810743594062610478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 1022431474152505358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 114358739402766) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 1117009263874179079) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 131953475846196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825364418639) (lf 124805308022816) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 6125057705276382412822) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 7674593214670058078230) (lf 155659)) (node (lf 99517413531813) (lf 14228185172) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1008908577555300406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 105785658228184424664121374) (lf 124805576097828) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1006739467) (lf 3490133) (lf 122056126218266) (lf 1006739467)) (node (lf 130304007577765) (lf 17046741118) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 8855473095452583051340) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528037642343) (lf 124808529248336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3506559) (lf 8191291218610912624696) (lf 12013723795)) (node (lf 12148170915) (lf 1144030862041055262) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 139652339056726) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 122055186694156) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111373) (lf 123154362794038) (lf 1812111373) (lf 1812111373)) (node (lf 105015911276699) (lf 837765192095285294) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 16845488142) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 6124994653782087483412) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3375405) (lf 7969849206241004863510) (lf 1597579)) (node (lf 1035920284480454790) (lf 126452897726554) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1144039658134208566) (lf 5973286983) (lf 5973286983)) (node (lf 6510288977) (lf 1022439172344627238) (lf 6510288977) (lf 6510288977))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 118757993938976) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 1026916379263352862) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 1080977167783510094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 614443) (lf 78074720927756) (lf 614443) (lf 614443))) (node (node (lf 30238650343447) (lf 9060433950) (lf 14496235580) (lf 30238650343447)) (node (lf 101716973740181) (lf 1035951066443415582) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 125359358771296) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506990543024) (lf 7305586271203111387150) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18144022454295) (lf 1035930177802911802) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705583) (lf 9371873826633658515502) (lf 69823216705583) (lf 69823216705583)) (node (lf 136903762043033) (lf 1022405086409916438) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 7010483405318030360596) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 188423) (lf 3424567) (lf 7010483408616565243930) (lf 188423)) (node (lf 12416524455) (lf 1144037459715145824) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1080966172667232314) (lf 6107537483) (lf 6107537483)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 96768163708966) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 6040240158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 117661971955796) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224444023323630321834) (lf 5903651734897633214476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 95666571755566) (lf 118760409858116) (lf 2214797333)) (node (lf 34638307680295) (lf 95669054717996) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 139653412798566) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 7674584203072756809742) (lf 2023651) (lf 2023651))) (node (node (lf 34636696838159) (lf 13691314252) (lf 34636696838159) (lf 34636696838159)) (node (lf 12752191664) (lf 131953073193006) (lf 12752191664) (lf 12752191664)) (node (lf 6510305365) (lf 1022407285701640218) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544902529086) (lf 936830091722719252) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1106053) (lf 3260741) (lf 101165404979226) (lf 1106053)) (node (lf 12550791339) (lf 1117019160485757030) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 113263388508236) (lf 130306155323589) (lf 130306155323589)) (node (lf 9003074083391570215076) (lf 1130525565012131902) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456911) (lf 3506547) (lf 104465416306736) (lf 11879456911)) (node (lf 132503030849705) (lf 1144016568389681182) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 9372062998708729348180) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 747674510937079820) (lf 7584211023) (lf 7584211023))) (node (node (lf 7969822190145161576596) (lf 1026919677798285319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 1080958476085837868) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1022435872064864268) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852433461) (lf 9529950222) (lf 7852433461) (lf 7852433461))) (node (node (lf 123156108083344) (lf 1144027563976278094) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 117659824472116) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701911) (lf 1022408385615937568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 7010456384819777716246) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3293463) (lf 7010555464011580047382) (lf 548883)) (node (lf 6641602578041397330052) (lf 117656804606038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 13690830902) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699579599) (lf 1022439172210409508) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476770955) (lf 3473751) (lf 101165807632416) (lf 11476770955)) (node (lf 1062946280693907620) (lf 837764092583575582) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945547) (lf 131955086458956) (lf 122609573945547) (lf 122609573945547)) (node (lf 66527500738633) (lf 14496325720) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 125353386082309) (lf 12348883000) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1035945568885194782) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 1144037459110920282) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 5903624714399380570126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 221197) (lf 442373) (lf 221197) (lf 221197)) (node (lf 1126004372998013082) (lf 1116988373153005614) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426865689) (lf 1022407285298987028) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 8191029990041315360788) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 737285) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 16107044918) (lf 7047028805) (lf 7047028805)) (node (lf 12986944728738332016672) (lf 124806381404208) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918813498284261508) (lf 3318163) (lf 7305658340891777351716) (lf 918813498284261508)) (node (lf 97318524510351) (lf 11677319198) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056429) (lf 6789068428839538032652) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 136348502523934) (lf 7969930293024530235454) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 1035953265466703902) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 139653010145376) (lf 134704470204565) (lf 134704470204565)) (node (lf 974947) (lf 6125012664882062114830) (lf 974947) (lf 974947))) (node (node (lf 18144022421519) (lf 12483354682) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672799) (lf 1080959575597465646) (lf 69823216672799) (lf 69823216672799)) (node (lf 136903762026697) (lf 1022418280549646358) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905708437688) (lf 7674584206371291693076) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1237127) (lf 3309881) (lf 720660609754202138) (lf 1237127)) (node (lf 828759099802173604) (lf 1080989263955099748) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13758980235) (lf 9371954898024021098554) (lf 13758980235) (lf 13758980235)) (node (lf 1876069) (lf 16845832248) (lf 1876069) (lf 1876069))) (node (node (lf 1140973581) (lf 3391851) (lf 855775192826740774) (lf 1140973581)) (node (lf 1450033) (lf 136347495350302) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 8486529211176512684116) (lf 132505178595533) (lf 132505178595533)) (node (lf 7315693645) (lf 8191048000041778364428) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 122059079008326) (lf 5972959257)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 139654620758136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 91268994875406) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572614550798358) (lf 113258623877198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12349472928) (lf 837768490630168628) (lf 12349472928) (lf 12349472928)) (node (lf 745557) (lf 124804905009178) (lf 745557) (lf 745557)) (node (lf 140204310257855) (lf 104463537258516) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646727) (lf 3227975) (lf 7305766421785276301338) (lf 1646727)) (node (lf 1417261) (lf 1144040758250029158) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 9150539935839179931724) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 108203214782563847118798886) (lf 1022431477776384068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3408249) (lf 118759067680816) (lf 14026940557)) (node (lf 11879686313) (lf 13690830878) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 1080981565830021206) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449927727) (lf 101164465455116) (lf 7449927727) (lf 7449927727))) (node (node (lf 6107389979) (lf 12080685108) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 9371972904725949218860) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 675618016075104270) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547861) (lf 104463134605326) (lf 16443547861) (lf 16443547861))) (node (node (lf 11476967587) (lf 116557158760532) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 123157382692916) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701855) (lf 1022421579755667488) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 84672461881366) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 101165136543766) (lf 1335429)) (node (lf 1368103) (lf 1026938371845161046) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 14227767350) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1144037465621446862) (lf 1022413883576811558) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 13624270987) (lf 3211609) (lf 7674701306558673305632) (lf 13624270987)) (node (lf 1062946280693858444) (lf 1035922479140667422) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858267791) (lf 116562057658446) (lf 114912858267791) (lf 114912858267791)) (node (lf 909421) (lf 15235530846) (lf 909421) (lf 909421))) (node (node (lf 117108257235091) (lf 1105925) (lf 104460584468540) (lf 117108257235091)) (node (lf 33538930286613) (lf 1144031961552699422) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 15435874394) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510795824) (lf 666610817155891214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 270357) (lf 139646903238710) (lf 270357) (lf 270357)) (node (lf 4094124085) (lf 9150422825756193669166) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297449857048) (lf 124804502355988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16577781975) (lf 6789095454835348815892) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3522863) (lf 8191291199919214952470) (lf 303109)) (node (lf 3288670245) (lf 139647037456474) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 17046683702) (lf 13490512069) (lf 13490512069)) (node (lf 123709622460577) (lf 1022435874480783408) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43433863667727) (lf 3375461) (lf 7674674287159932289060) (lf 43433863667727)) (node (lf 105015240155279) (lf 927840484519739422) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 131955220676686) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056431) (lf 666609717644263436) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 1105950) (lf 118760007204926) (lf 963853893275631750)) (node (lf 1098979476296319124) (lf 1117019159478976542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 9372026978707803340900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 8191048001141289992206) (lf 679987) (lf 679987))) (node (node (lf 52229017165839) (lf 1026932874152804428) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325167) (lf 9371954891426951331886) (lf 17114325167) (lf 17114325167)) (node (lf 9150593986187843240136) (lf 1022431474689376278) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905573990584) (lf 91269397528596) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 204807) (lf 3473723) (lf 7010510430214329516058) (lf 204807)) (node (lf 3959808043) (lf 15301640197) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 131953878499386) (lf 1679437) (lf 1679437)) (node (lf 107598382910851810972958756) (lf 124809468690492) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2214731789) (lf 3375473) (lf 104464745218086) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 927843783054671902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353743) (lf 9371972926716181774420) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 7010483400919983849484) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393367) (lf 1035923580867362862) (lf 13959495760) (lf 12416393367)) (node (lf 66524279136309) (lf 102266124582956) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1022401787203895308) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 7305739393590442262542) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1035941173053407310) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 8264979113515059462196) (lf 13356277955) (lf 13356277955)) (node (lf 794701) (lf 1022431474957811738) (lf 794701) (lf 794701)) (node (lf 1148555360443547838) (lf 8191291198819703324692) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1646725) (lf 3440975) (lf 104463939911706) (lf 1646725)) (node (lf 33538124849165) (lf 16643981317) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062962225558880396) (lf 117661435084876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1108016365720846534) (lf 1022431477910601798) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 3187075) (lf 891813885987225656) (lf 1204243)) (node (lf 132503030833297) (lf 1026933971449659422) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 8191210129628363997196) (lf 16175194343) (lf 16175194343))) (node (node (lf 12483518610) (lf 102263641554998) (lf 12483518610) (lf 12483518610)) (node (lf 34638710399003) (lf 136350985551916) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 107761669537806) (lf 2023543) (lf 2023543))) (node (node (lf 8338730055520019054755) (lf 1026937272333533268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 9371972909123995729972) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364451407) (lf 1022435873407041568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 7969714098252183502870) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 999881586957058070) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 14362386518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 737334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338129) (lf 1022424878693253158) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3342681) (lf 7969930276531855818784) (lf 1155085)) (node (lf 34637904994319) (lf 837765192095219742) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439695047) (lf 8855401038958056620110) (lf 122609439695047) (lf 122609439695047)) (node (lf 909387) (lf 5682236762817187397644) (lf 909387) (lf 909387))) (node (node (lf 954846693886673028) (lf 102263641554974) (lf 999907975236206652) (lf 954846693886673028)) (node (lf 93091568025198314593337364) (lf 136347495645214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 1144050653250650202) (lf 5704818709) (lf 5704818709)) (node (lf 132507124990128) (lf 6124994650483552600078) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 4093812749) (lf 963872583764852794) (lf 4093812749) (lf 4093812749)) (node (lf 34638576148527) (lf 8265060175009817395246) (lf 34638576148527) (lf 34638576148527)) (node (lf 119311441764505) (lf 1022439171136667668) (lf 119311441764505) (lf 119311441764505)) (node (lf 66527500640313) (lf 693635713455046676) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3391797) (lf 10067181590) (lf 1351813)) (node (lf 7046832169) (lf 15033171973) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 116560715481146) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976446263456) (lf 101161714024504) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 113811198713999) (lf 3506533) (lf 11006345252) (lf 113811198713999)) (node (lf 131403384938639) (lf 12080021534) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 8412679184486756958292) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859755) (lf 6124994649384040972300) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 11543085061) (lf 8191246189211708604484) (lf 1677910037)) (node (lf 31339772796951) (lf 16643981342) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 131956831289446) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 7010483402019495477262) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 1117004866700378188) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819308705) (lf 125356003328046) (lf 12819308705) (lf 12819308705)) (node (lf 9150593986187843141784) (lf 10067140630) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089211) (lf 7010591491709087449108) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204817) (lf 3547567) (lf 7010555466210603302938) (lf 204817)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 5167947789) (lf 139650460008506) (lf 5167947789) (lf 5167947789)) (node (lf 1099008066820260036) (lf 1022425979815510078) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5436088337) (lf 3506545) (lf 101166881374256) (lf 5436088337)) (node (lf 11879702701) (lf 1026922976333217822) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 9371981933915436531796) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906480301) (lf 738667308729532428) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877013) (lf 11677319173) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 8855364991469339918380) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881943) (lf 124803965485068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131093) (lf 101164599672846) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830169) (lf 1117005966346223694) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 8855364995867386429492) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034767) (lf 124804905369626) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 9932963860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384601) (lf 3211601) (lf 8191291202118238208026) (lf 1384601)) (node (lf 97318390292645) (lf 1144050653720461432) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 8855464088253328293964) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454243941) (lf 15235334214) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 3383707) (lf 104465953177656) (lf 10403094675)) (node (lf 3691421747) (lf 1144027563506122782) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 126458199326806) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 108861046964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214813717) (lf 116557158711350) (lf 2214813717) (lf 2214813717)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1022435872199081998) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 118756785979406) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 1117009264881107028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9372026952319524274228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 52232641437727) (lf 15235022880) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326223) (lf 738672806287671318) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p31804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c33c47e18da2004c23d806700e2031c4b0801700ea19a4112899100ee006423d80670cd210643c082530de21ee401d803f075a086424191e904e209cc77144838f021bc43dc83ad04323d1485784830fc14a4e3239292918f00ec01f829690ef231c4798876a5271da432f48bd91ba22f2948c5ab0a6d4a3e375866c8fdb23ac3f68064a51b2254403c8f7100d4a2e2da80849ceb058473a48e191f6238439c480191f220023fec83d115e1ff2944c54b090a2732943c0f902594a1694285dd0bbe17846515285a50a32cc2f88cf8a50b17cc2fb8c9aa50732942fe8ceaa503179c2f58c98a4ff49fc9408c7b0b9a3332940c5c70b9231c293fcd0d18f2174c665527d82b204ca93dc41b095d49e62da927789d2021293ac34d1206211e4798846a4e71d94937c8f311c7238c39c483f92020c7447d883e913323ac44c47f791ee1fda92dd26f24b633c2937c5f30bfa32a2936c7810dd615e42bb85db08021f348f8866ca4d7491c42b47f591f21fd28ddc5c7187d3a060b18e7581e20212716c3a3074e2e4270ad26d24e61d343a286b70e7a1c7c38e87af24d6093407a8e15010a46ec02986791c5a29b270ac03f00823a7470a86511ce938b674e8e2d0cd63a02936d2730e9a1d1435b873d24d649b438f871d0cbe1ebc330824d01ea0104042801f049a0da417a820ea4db49cc35b926f24da093438f52738e8a1adc39e871d08821eb2936d26b24da49ac35b87231a26296452d808509d2139469385c9190549c60798084a4df1d1439e87aea4db296452d9258a4d71d1439e87ad02ca1eba64ec5f30bee3272934d16d1089499e2cb87ef80ca1fbc44d5265913223ac440526385ee021252fca5d14be0212930c0e90109497e2e68cd4a4bb0594042417985d60f320bbc179004605da92dc5f71941496617d82f90109495e37e82c88a770dfc42d85c48a6714cc3a0853aa4ab0f7c1eb8530a41f1efc383920e90b7216c42f88a8a4a71efc3c986ff0fa949463de83a31165490e3c59242a46348c43ea488d91e62232927c8b510f5430e8a48651218549360b2824d249703d4042524990be216a923c8dd1191479e35491e710ad47963de83a323c947ae32291eaa48b039c062524382520d42920c4050cd948fe0498174a47b06140cb8f9aa4770fdc23b5239899e12a291bc44b08dd48d63f78064913b2274427c8af109d209e27e854e8fcf1f9c41352338dae1c72918c74b071548be37287c4a45b1bf439148d191a21aa2915c6f90fa548a63ca87d2a44f1f0413383b3071d489613386c6a4470fdc2375219a4322232910c7430eae14d23e5c7b90f95487e03e808103cd487637c87d891671e143e447e38fc622ca8eac06523aa0d8a2ddc105027516062c0854e8b6f16dc04085baa4371424285802e8af71f043ca83b50fad15d62bd87490ae91f1e37987b90f0a0eb43e3521991e6240a90bc45308a200ba90ac7b90f021bac3e352138c8a19c2908c6490e0210543cb867ca41f0ee43ea520d8c92193411248cf8d520a9446788fb105d229e3f188a6a41716b4042520991f62282903c44f089a00ba902c02b02e9480e33f866ea3e347c448152018c96193401751ff8f0617f43e251fd91fa235a8fdc6cd23da1c54416c82d11fe235a8fcc6e523ef1ee43e348378c8e1b748df47e18c8a1aa446787e1105e231448082ab0ce212143e647e58fca20da8fac66f23e720c48f8c8f3118d47be12b82a4a3db094c16882a4a3d7101433851e98f9a476c15251e791ba23428f2c30306f5478e12b83030705478627c854c8f8b1ee43e251df8f721f348ed82a8a3bb237441951db906623744824135819603240118079026947661118703044d475e02882230e0646928eac84d0fdf23543f751d387ae106219ec03f048607b4109433386661d0c19e42b180a2091415882228207040c0808758a3a30c141c540ad8dfa02cc05686d7012209a436351cf807a1dac3b68122892b10e424a84eea39b1d2c3ab8572a39718d439151c98aaa15743ac51c7807a057404251c583da08421eec05307ba112c20b51c3848a090c147449f893e0f7420b51c1886e10e423751bf8f82098436351bd8e02112c36351af84ba46ba8d9c051236546ee0288247010946e607f811ca36f08f41ae51b581fe057408e51b3844e00b420d51b18872124c27951af8e060b1a8d6d0ab0e22428a8d5c0ff065604728d4d1a7015e1b7c14751a7807602b28d0c05123414696121805103da089a8d1c2b1233d468611380170109467e0288245045121ae47b886aa33b1efc3c69196a3371374042519987060754429c85311f6204a8cbc707076e1f528cac3a5016e07428c9c36f06e202128c8c7b90f0a0ebc3e6518f91c623cc42a518d81fa04828bfc7b9075245fc8b787cca31701e42dc518991fe2142278c7b906061e141c1916f0f8d13ae275807d09e1461e3e08261071d45ae32187650da245aa8c2c3050675460e323865ea303202c47587f8a2ff1ee41d4816b073209541bf517d873607f40888faca2f70da419b5179887e1eb28bbc171070545d609481cea2e708348b8c64707ee199a8b7c90122db23ec4294d158b9634528b5c1fd0cb545a63fb88f710f9459e1eb84370ed21dac1fe51658f7605c41bf48fd91fe23f28b1c7e3120d45861ee841ea2bf17942228405090d) (ReplayFast.packedGroup 6 0x44a05cc045017102ee02280ba817b011405e421d8092087210fc049043d086e024821a87db00e41f6422180920882204c04b0811102e025840a880f012c203440d809610323e4c7b90f9119be322866e917323ec45c48b591fe230a444c8ff1111219e46a886690472354411488391aa233241dc8d510751fee46a87fa90e32354441486f91aa21c2432c8eb10c920864758820901723ac405485f91d621ba421c85f1085205e42f8816912322d44484887916a221a40ac8b51029234646e88d09177237446d48b191e623c2420c8f3108122be47988ba90bb2174458486990ba21a244fc85d113d221642e888490eb217443a483d915e20f2412c8af10492076457881c802323e4008486391f2218a3eec8f70fb9207e47b881e8e7323a439c47f391ce1ce23f8c8e50e711aa646986a880cb1fcc03247eb8fe201923f4c7eb00c91f7e3f4806480231f7c00852038dc6191490147338bf60ea40b8837d0e6e1ee41bf86a70e661a843e692f39202228647d88a10b890dee3de837a87071ef41c1437d8f7a0df21c0c7bd07011f363dc87cc8b8b1eec2e246558c86195232cc6430cb1195e32186568cb7190c32d52d9809a4b6293ec04f24f94ac63df92b08ce31efc3385245809a491294bc649252d4b0626792c0a5771b5c95d52ad8dae4ab290ec7bf243948ae3df922aa4531efc91451d78486475a8ecc05123b1474e02991d28b77013c2dd51ff8de247fa8e8c7c123a1127e029849ea38b090c8e251b5807a46d28dcc03d2371465e3df919684470144111422580a20892113c051044d08ae028822a8837014c20d441f80a6107a20cc0530831105e0298416883b014c20e516180a645823ebc7bf0fad1f563df87d48fb31efc3ec47d38f7e1f4a3edc7bf0fb508a60288228842300fc10843938f820e4a058c03b016102be01d80ae83ef19340fb43e18c960f82090c03d0241047e01e811e823b00f408e40c7809a031a065c04d019519f6324867ca31b00f48c64137809e04da09dc04f027504e602781388193013406440c3809a030a062c04d018902ce01d80b28267013c09952f1807a048a330c6470cc1199632386648cf7192433d46798c9219e233bc6490ced083e01f820e842b00fc10a4213807e084a1fdc04107f50fe602083f887ff01041ff43fd80820ff21c5c7c107150e363e0838c871f1f041c743918f820e42331c6470cc5199e3238666a5bb013496e52ef8daa4a4a906c0512419459e02091669dc309d41388ee0a5db0ed40bb47dd8fba0042975c44b08e94ba6061809525cf025c36352e59f0606a484452e38b0e40ea970c6bf04da09ac3ac92df8a1a143c0175163a12a448c316912690f7458c43d52dd81d2124496c52db8e7e1d1c3d652d9812e031296bc04d00a20b1a96ac6f30c0602dc8c891db05554b4e3b487ac84f31b440fe8278a5a34b3c2f785e116414b3e68685fb16554b360298574a5971bbc3c087cca593193435f821305214b1e3b585b10f6145e67b7829d21ad197e3b491790cbd4a463c8876b0b3a1ec293dc02708a649ea3dbc76b25211ed63da873b0f6d4b16320928b8b664a2a961d2bd18e2173c63c52c18df63f5e22584aa9fa73f5c78a847f1fa54afe00d801d02e94af62ec85d119954aee37d84cf0e454ae63b585af0f594ade37d84d50e394ad647e88b6a55f19143778789043219ba428c03d00824aba3f3c7e710a115663a085590f614ace8f982a4a15b07f410c90aca553192495452b18f1a19c285aced51f313ffe85a8fff068a42b2415c8dd10554abe2d58532a55b00ec02084e108f14aae0c38dc2a5531e3c94b52a7859e0a92952c6fb09ae1c8a951c6f70e3d21e646e8878a54317cc3e24ed59d963b540c390449d9705fc0c98eca8aaf155c3ac529f8c6e079a94ec30f0eb14a6e3de8257073e0dea94ac03d007e4a52414c8bb11e620a294cc96f252b0da419951f585ea0a5a8c7c6bb0e4540be8ee885691c723cc27b88e29193463c39c48c78dde1e2410c91f50551120e241803f1c26120c020929314b239cc3288e9a906708bc71447e18df6135c38e46718df21f52241c9910fc21cec033801700ea19c4520848314d61bdc94b871f05d6088a241c76b14061cec020929314b201cc00a8067003201dc70a866909062a1c91586f90c1a182c38e89330266278c20c8a1f09c204a420289c507ce40ba241c76d12de01049498a5900e201d403980770cd246840098067003200fc771896110661c7c38e82f509ae25044f18419018e120a419c96100e201d403980770cd2468401d801300ce006401f86bb0df6278c20c80c70906250417a82908907094c36881fd090519c63f0876d12de1cec020929314b2190c038801300ce005c01f80751c2a3b8c4b08223252e29ac10c87890dde24cc06183ab25322a1c3dc85ef0f9a241446e883311924a5433888c70e3e10044a086fb04a61b440fe848313c54a6601f86f90e3e1f5417a83b5128226b41ca81fd21594a5e37b86788fc338543f08a870f1a1be43d7871f077a1f5294ac6eb059e3b8c17a896112820eb410c825305491f863f089e30df61c7426b84cf215f271452085c914611f863f085eb0bfa290450f8f458f22168c3d647e18fc23b8e37e82eb0e3d1f863f082f5118d1f86020929314b2019c00b807512821f84535878f0dee)) (q (ReplayFast.packedGroup 6 0x520e0b993c10185520628e947f81f2044a23cc4790d6211c2a3ec30b04d60e42a3dc15b023d51e6335821ca8ef055c1238372903f207c10d8299018551d635986c508e951ce014802502f521d643a8810a8e31474256c3d307d1129e25384aca8df18b48ac546d80fe16faa35c0790b7d51a607784f2a8cf514427a54658256003410d54638ed651863c687ae9faf1c147eb545f8e761d2429a545d8d561ae423a53dd8dbe4f72402c8691009516e0b185bea8b31c448ae5457820a49f2a2ac1070721514e35886c5051d5146231846b0d8d513e11c8037008e050c91a45298a4614a43ac544d892e031aa25d2470fe151260858758a88f0ca408e54458486088aa21c52b023d51062b18136a87f03fc08f543d8ff622b2a1dc4930ada105aa1cc08d015d50de04c81748e6b022c07180c48e5f1cbc39a9435a3ee45bc1bd5433811e03bc05754318492084aa17c8b10f4550b627e84f9199550ae3b9921b0a6d50a604480baa84f10c474354259cf238943358e8ca8471d2c3ab8576a3c710dc8f154219162240a0ffc1eb03fd507e1428210a83b1e44a0e48f9843223e2a0ec7c1060a1db41c886bf0eb1506e0af92f0a833058c2dc807d03cd505e1868390a82b03ac059541382aa04e2a08c3bf21f5503e07280c8a81b1c04363540b811a05d2a04c0e30165501e0dd8f3ea74b0bfc9d25405847648d2907c3b904ce483c3a58392a80713e49db5401871a0e3c3a586bb0fa94ffe1338392a7f748d49fd53fd8ef21f229bbc3b926ed4fee44d8592a7f3041409b53f785fe0d329fac6bb07254fce3b98758a7e301e408f51ab8de646aa9f7c1f90ca94fb63808797082a19da9f5c1fd0eca1952459c3af11654fa63538382a7cf0ec43e453e581e2079a9f1c3a504ae23c29f0c25d05254f7e12e82c8a7bb097436353db87ce196a9ecc20d06754b8618292e123a14f5e22486f509154eb618183a127594f5610c9242a7a7485c36346a98fca1aa298dc77126354f469708390a79f168c9de53798fae1f643a59378a79b1b6c9e5c7712305402e10c900aa7931e343eb53c7811600ba9e2c1d920994d9e3839366a7670ed49d987d8a7871e3c9da53c187664e729dfc3b305be0f2a9dec7912769352e3c2877f1a954eee3789190a7731e349da53b78252160c2a753b58eda0da43d853b38d7647429d8c15302654ebe1828390a75b22a44539249120e23c43509190a757083433053a9a3e24aba9d3c7970cf14e96322878924dd4e8e182838ca3db1bd48f653a184da0e3a8b9c76f22e54e7e1679398a73b099c8e8539b91621e929ccc0b70dea0a9a9cbc1a70356409a9cac30324854e4e1eb8536a6934d242a75391842e19f22c0c1290f1613e42c048278252209a8bdc76d22f54e3e3628292a71b04a43c58826a717112405b86f509114e26181837ca70f056409c538597fa0e5c62b538390861ce2815c12920554e062258610a6ff091c114537d80f601fc0f3537b8e761d0c3ea93798d760e2a9bbc70704ce23ca9bac16126e7079c03d8372a6e3141c29a536f87de14c29b6c16b06f94dae1828336a6d305540995367876e1f6a9b2c20d26c71b743335361876a4d5a9afc7090d8d4d76130838aa6b71a6c1c15359860a1d629abc26123a14d56135935384da486a9a8c08f234d4d3e101828ea69b1e4c37f87d2a6470ecc9915219a432153a187c025061d44168828545202d4d2e1eb8416a69322443f953478a0e14c29a2c1a720594d0e1db9252a6830764854533f87d221a4032533da35212a299dc8f70f424ce645a88eca66f1b6c1f99182a66b0d4c19a53338126030a998c76b0b5e1ec2997c0fd02654cb6082932b82ae04ca994c1e523254c9e3ae86810f45232e22484fd118a232c904924f1122171424581bb0aa5099616482cb04ca089a41ec83d0fd54c960ae811ca647099c1c553218126032a98fc10302394c763f5883d05b14c6e1068334a3d347a48ae531987ee14c298bc76f23054c561fb85070b321dbc2985313899a112c911c6db24454c4604980c4a61f133422584a4a61b1c1c985c78d0fa54c262d587b4a60f0ba41728084a60b1c1c9145303876e4c0638387d8a5ff05c484152fd8db61dbc1fb918291d71e548cb44b3896623aa97dc0e901914be63829228a5ef03cc0f352f58ab616fa974c7050c1a1f4a96acf4303623caa965c24904294b2617982ef01094a3e0158132a50f0414099527b8ebe16343d042db8fd620f416d52798aea15cc2878132a4db095c1c152418a8a40fa918c78d23f71c143e951f581ce03228f6c25311a1129e35c84a6a3d344343cf9158a3c70f5c20d51df8f7249b229dc7bd0a7546ae3dc91e8a3331ef48cc51a9809a4ba28bbc6472591457e00d927a9d97139c93c4e7585a247ea47fc6f323bd02b601d80ac91f700ec8d448f987564b5232fc6470cbd231e32288c691ef1e1c92048f38f7e48c2478c7bd22ed13c61d184f091d71bb48af48e98f724b2a2acc7490ab1239e0ca8eca91cb011c94348dd8c8a4a3a46dc6d923e923561268e7491a71ba48f64135809e04d2466c39f23c522ce3dc88b2824700ec09148c382ba46aa1bfc7bd06fd194e32186528cdb19143364201806e08020ffc03703fd0fa601c83e887d700e41f540a78066029a097c047025d04b6023812c8257011c0954113806a) (ReplayFast.packedGroup 6 0x36146c3804b1ef6015c33a81e102123e0c334805b00b21e7c34a888311360cc424f81368ae3000c0248f4f28ee3d7c6c28d8700963dec02b867503c204247c1833d1e9615c47bf879f12d6540418c811d1e3115c60248f4f1b0a361c0258f7b00ae19d40f08109065d07860258f7b00923d3c02b8f830cea000c0f08d871b0a1d0c3b5876f28ee0cf47af8f4b0ae23dfc294852d1eee259c78c41f58dba460a02bc0491e9e012c7bd8d871b0a015c113802903ea18942b491b3026d18960258f7b00923d3c02b822700520cbc7bf91a51e96000c0f0876b28ee3d7c7c185718ede1dac4fe879f1eee25ac29783191e310cbe0ac944080af01247a791a51e96012c7bd808300fe015c7bf8563083600ac09b405780923d3c1238f5f1f0601fc001857f0f3e1ed44b583191e32015607e811c8007012c7bd8d851b0e078400187730ae2042409980491e9e36146c3804b1ef607843b980030ad207d42b1807f02aa089c02a8f428007000c197815702b23d7c7bf879f1f05000e0f083110a22000c02b832f0236127c78c88971002044a197c32f03c21dcc0248f4f00963dec6c38d851031127e0f0851100ae016c0aa81591e863dfc24f859686630784288804b1ef6015c02d853d0ac6164c7bf432f865e012c7bd843b086e02040f087730a6e141c2858136865f02040f0877300963dec6c38d8501fa0cbc7af832711310cbe0f0804b1ef610ec041808100fa1dcc31241e183c2012c7bd86730ac63dfc4ee832f1e320cc47bb916707ae27d43b8865d1f050cc61978f1900963dec33985631efe1474502432f93ba012c7bd86730ac63dfc0f0918d06620cbc3b687711e963d7c4fa8f771f0627f63cf865114a527d61eb83fc93bb012c7bd86730ac63dfc2b68f810a7a07840248f4f0106104c21c8437234a089c7c18f7d1eee3d2c01486230ca2277428e8f19231a51ec3b8863f14712776002805700b616441f5886790ce226a339c673010204e2339c9dd1efe3e0c339813702a6055c78c8f5f0f6a1e7c28d89fc8ce707840258f7b005603f420d8f190ce619743b883fd1eee14744fe89f50f3e19447af832d1e9519760f080491e9e51dc7af879f13fa25ac28e83191eee3d2c32e83fc8ce7012c7bd80491e9e19cc39d876d22ce1da4a7d8f771e96147432889f493bb012c7bd80491e9e3e0c0f08159087604dc2de80fd0eda459c3d587691e323ddc7af833d1e96259e18c865112cd07860248f4f00963dec6c38d8503c205642b1843b103304dc01581090cea106a0f0cd851b0e012c7bd81e11e86055440c8571122b0424099462580923d3c0258f7b1b0e36143128227005207d444cc569026d18967bf80491e9e012c7bd804f1b0e361433a86251f0604243cf8137122a104c04245698ad215c43ac41e180923d3c0258f7b1b0e361440c85690ae21d6408481f500aa089c03f813280ab012c7bd856d1f0236146c38571021214f47bf849f00923d3c20a8625269a3e0c02a879f26563d7a02ac05500ae016c540859513ba226430181e0903301247a7804b1ef6285433a950483c320640f055059b0a361c084813a942b3dfc0248f4f00963dec8f18f772a0a46947a586651f0619444fa8a150b06294a8d9c08100fe46caa82d50502ae1ed2a82c13700521ed4a81c247044d50ee07e8153026d189633a87ac893f01247a7804b1ef6361c6c2861b0c5a18947be8f810872124ca1d856d093e1074015802d0ce604dc03f8079044646c427686d70e3e0ab4a74550182a6055c78c83191ebd53fe0f6820ea9fb03b48d354fb867a19e2a7cc30b04d60e2a5cec4c109762e72a7bc6df052953d60af91b8a9231d74a4854f38f1a52e2a78c0f301ea0f2aa77c6d709ca53b60758474a9d7039499954e98e361c6436354e789fa17129cdd39b120553961da921ca9c718fca70c72529bf0f0c3da54dd826615d2a6dc78523ed53663cb92e0a9af00a410954d58dee1c7298cc76f2631534e324879727e5534637c94b8a7e7141c9f954cfa99e1ed42d985b50e4f4964392c7270d561c92a67c4e90c62139ca66d1930f69532e36b84e10e3923de32288f6a9931e543eb54c78052088aa62c3b524a54cee37386450d0e4ceaa61c157027153061da93c8a97f10543cb8572a5431e0c95054bd8dba0a4aa5dc68d0f4146f632491bca9730ed43ea54b782e23fbaa5ad249121247da8b8c76f22e152cea4787a0a9631e8499c866ca95f47dc350837a8a2b2104458926f063e14543d254ad91622362a55c6f9245152a6305934ca94f18349a654a58c1a48c2a51c7490f591cb6423812506991ca60b881291fdd153e39687290e561d6c423888d069a153c1a9857f0f61528612a837a9a531b943bc868d1a5247daa4fc28f052a0bcc05753538eae51f49a98390a93b133491b51738dbe45caa4dc5ab06d21ed28bac3af22e94cd64828903117a22c432a87a303f24cd2a4cc74b06695236a468904a92f0c148c2833502ba047aa4ac20d0dba0a3aa17d42f1205524e28385bea9231a34329548f917223ba9f7c8bd27dd523645d8714a91747f43e253ab8dba4eaa970c7c125c134a68fe87129a2b3454694529f81e64a7aa44c10328f5503620d841707ba50323d4c1570f561ea409b81098212041c3ac54878116038c8d380af0e6a030c9eec44b0e124f72a42c7030589))) (q (q (ReplayFast.packedGroup 6 0x168c2ba55ed8e1212a2311c62309021322af5c6d90e4157a608f92f10046555410391a6800b00141f455e781da56c2af2c0e72665578e8b484c8abc31aec36284aeabbf1aac35d828eabbb01040778469010a00841fd40998136026436355db81e613d2ac2c0ef2b095766183802eabaf1b7c363544583da5112aeac6fb0896574e36b86c6a4e30554938526986060d44934837aaaf355e41f453598f824d62ae8c3070612485aae7c2af2b9b039c8d455cb8e821d243d845598aea1e442ac8572ab93192c32487530e8e15ccae3c4390831328e6518b1715fe17c45914ca3ab8e328c2fc8cf2ab8f17fc2fa8caaa8d714cc298877323714606aa080fb23010b2e03e946a85870b2c35d82c2854f1ba415355ad98261834610559fab3e56b2ae1d12903463f728bad5c322e95716182917aab87205c4849190ab47568c23755c1876a4deaadcc6012b7111c623884750db627d2adfd59f1a1956f6325864707f956deadb81d0ab77039498855b9916645d4adbc815120d495e1759256ab6b567c66555af897656ba1bec39706f956ce07595b1811a469aad7c0b71ef9567e2e5959eab5b5694686533b8f0e160c99d55ab815256a6131809cab4f095c27855a58baa332aad1c6df234e11e2ad0c7490e821eb2acfc5cf1999567621583d308fa21f2acdd23511361652accc4a723c655c41ee87010955565e1fc957107b21292a24c10d289145c636d9170ab2b0a0c363556d88fa55b2ac9c61f0b861812ac8c1eb0435563ea2880aeab1b007400a815f08820212aa1c43b0109349604495429a2b349468a558b81ca5552ac4c439092e105aac3c4a10e69561623480ae852f126c07480c4851b0a343598296a857008c00e8015005250aaac1c12f2b0321d4205557f8622044a8c0d181025555f60b19538aaf7008c8d3557990ce1642abbc20f03ea084aabac0eb015d55ce07591a6aae30f5c21b83f8a87b10fc2dc460781aa120430f85c3017650f4303556f8e0e494ca8182c4aadb1094203556b909e203aab4c087019e02eaab3c6d50e3d559621d8416aac711641f455618116038c057555f87a621f62a584068fef1324440887d10ca1fdc1f4800b0175557607e8136aab71c143ec5559888218dc2df5557811a23eaaaac015003a0212aa9c01300360212aa5d54b023d0cb6081811e864b0cb41928758aaa3109423e84c8aa9f110407984ec918b23844629212aa9b0474aa5d1cf0205552602583d3267d551e1928212aa8b023c04886c6aa7f157ca9f489d8b2e22741b154ff848653faaa1c47f017555060dd942888130f4c3358408a88703fca21553f82b24fe2a9ec0e3234d54ee283857caa7300ec07580848923124424e86c6aa6f108c1e9840707d2218c43655358e0a1f6a97cc60f25f10f6e1ed83fe8fc31b543f042af855e0ae436355338a8a04b23f5c7eb109e0d7210fc825043d501601b8145008e10d4a02518b80fa462aa98c24b0cc154be2509310aa5b13cc27686d708ed54ae1598225004a031aa8cc039085a48d2754c0890171239e4738ea903063ac2738c5451b7922e632a88b9118938160499200893f544c24f4ccf8d7e333a6cacd971c0a390418d8d949cdf03446be4ccf852a54841494c8d8d0e333a637c6491cde31bc1f38c8d191319fc6444e6f8d1a1a0464383e719b138467378e7108563a1a419d519106638420ffc31b03fd54a60a781471b3938e635f86490c9a38e2a93c0e30116030aa92c03f00760a52a8ec6bf0eaa191c326873f05260a3c2b8951caa4748d43cf884d06c55486323864d2861547e07080d31af9547619b8212aa37054c07e811e9b2f546c6cb83151b1d546e18b83191c0d546611d82351c0539be219842f1cdd545ea8b81950306362aa8bcd9702fe373aa8ac0d701be3592a89c01b00d202baa88c32b2755543e941811eaa1b022c0634e39a386089a714d4ad0e29385e70b8e39046238a270bc23f046a385a50ac43b1429542e406812c9b7736642a28d889a531b246944c9588fa150464a4cdb8d6a1af425884a51b7636d423e85411932170c6d24cd382b64bc2637c6470c923384636ccd30cfe336a635cc6f18da1a046355509828a150c946c12d251a1642a83c0ff024154165f9868117f154060679234a9f7226c2cb5477a37201ac2b8405582a60152a20c7f701714eae323864d0ce9349634086871a494a0e01180ae9be319446f851b3828204b28c6c04b008e36d28b3c0dd05b53d2e0578cc18046047265fc6470c9233043408cbe9b0f1d1c3a986490c9615e42bb849308312a0674d8e910f3e3932529c62b0c523a0a51cce730a3a3a4250ac6490c96156c20d49fd887a0fea4eec3451b4d15c601e857092d705749784967887a03bc23484f4913311a429848839bfa06140cb86251bbe368403591b89033065c0cd8d528c4b061431247ef844e0b123d4c83d05ad1a5619e82c48ceb092c10946738f864a14941465d9cf63a2c2a28dba8c4b377c0cb819b1b4235ac2b8c0ff093f0234900433181ea13ca197c6e50ef247da0f0c7712755000e02380031e55016e3f7859080b30d8444e859280af1aac35982c88007361c6c2804b00923dec7a780570cea078400187ad0f5e158c3d440039b0a361c0248f4f00963dec02b867503c20424001832f1efd000e2b8864f000601247a794771ebe) (ReplayFast.packedGroup 6 0x312b5bd12722561e7c87d56b5ac0a595c39156a38f2a1d62102d6a304095ace01f803d06755ac63a587da919f19143778219119d33ae3008ceaa427086490947398f721ce2b57c6f323ed5ab6346941f0a321e82a57c855295d1ce634e873924de4924a57c903295d1a76352869c99675ab465986030bf63292659cd0f0bf232cab56cb2d163217dc57a52258dfa4892053d127223614747e54087810e033c053561d8dfa5872b55c5112b7d14362bb85750a1a1062b54d1291ece072481056a78dae133c97556a5899e112c2394ec7833e3b1ab51c041007e199a102c2050cc15a863ca8572ad3f03948d4569d8f421464329569b8c8a1bb422488d099171a04645456980a64b7c2b4810eace311d4b388476ad3310d4acd568189f25a02819c67f20655a5e0888972ad2b1e3c33b56938dea2342289c7a10a26507a469c05100a619f2411c6c50521086e10d8823101914563bf82ff0a291dee10c88d28cdf1b8c343877b0cdd5a4636e8662ad1f05c4b3456818c8a5a0294ec02b005a4a72b27c75f2c9d59f63af967cad0f1b9cb43568d8302239ab45c3fd08f15a26011811ead0f12d43895685848e0b0ab41c6a324dd5a063c3926e9c531b243468e292c3159fe3438d30acfb19143bd88c483ef0c1c0fb567b8dfe1e4c33c5679a05e4e62b3bc7bd114622a493792490d4a0e0a28ac75f0a2959d621f83f88a7705c429d48cb880a232c47b41f784be07dab32c44b2cc959ce01f803b05194a5e0139296ace313741fe53d9899a4baa94bc02b02f93ee63b893d88da71e5c94b427d814a1b4c13e4ee99f72417c0c38ee8acdf4e64b349209105d3e1636988d09ec7491cb0f4f3d9e7a3fc40e4909287b30f6422a4f239ec6407c0db8f229ec706cc0d78f629d7b3e147d481c91e1d3a8676c8ea103923af2b36c15d287d59ae13093aeacd313ec2fc966788921712b32c4cd0955598e133838eacc33524b2fcd350d0234fab2ec68d1a85596e59c8ad104322abab2cc46508da1b1aa4fd545015d0a56a4f808d0529595e07680b2acab1aacb29c6b908dd3e8e21f83fc9f2b3e540cb8fa2840b08140175205804e4812b28d54529f9410e032888509913e8e7ca818b20853e567ca81851f45593e3be85830f49593604185bcac9703bcad856498cfe351ab23c2c505861c24988533d8d761afc362933c9a671a1c69956458136023423a5643a89205d2b20d1cd24fa15f299dc6ed080a232c90948c58f7613ec47048918ebe4cea3f9c78b0c8a101446287f3069222442a9563fa48e484ab1ec08d01614fbe346875d0d92523419782cf120a4fbc147563b85ea57aab1cc257060608641a582a52c6f477442454998e7652629a7c25f269d58d645e88bb0caa09c438a5633812a0e42b18d4c30272054c19b562f860605c427e88c927114c16305930483ef080c0fb49f98c9227e4900562d89d250e28cdc4e3233558ae364868d117a22eca0f84590e2558a6a46832f05a60b54482962923ba012402282aaac530cbc48288bd283e240c458948d0d1a1de4a1787a102a2546442691b68d5311243549398ac4f1b64b12c261051d588eb0b947ca85f1a34a17832ea56708649599578a91b1b94364832f0d1a5232b10c78d0fa9587e34092aeac3b097436c86c6ac3717ec0b887cb0f921a8434f87310a7558663b2868d2a9156de3798603016e56dc3e654318dbe53dca188292ac2f00940148174ac2b1aac39d87d4a91f1b443b2868d2a92523c9f556138d1a584a45cc6c90cfe22e4abc5613875a5524a10832ea4ef139c93b55798cfe4aba9b6c301072e4db2a50c301072a5282646c68d191955261ab877f0f45231632288c4913b054444e405982a20162a33c0ef28cd4f463e093d0a3bf19148ef551d885a55e2a5ac4232a91528e356951c9c731ab471c45238a46528a465c5f911954ede3c593b6a7631e14a5a4867884e219a1b0c15106c1188e2188622a30306ec8c046078112181a8bac60122e91cbe07e93b08d3b1a7439754038f16500a8bbc6ad22ed39d63748e74ac230c0cb0955dd8dfe5842a6dc6e529b554ce21e95dca4e3013c9384d2581aa3492204c42f081108be0a2953283ff08bc0ff449f8076127aa95c0e72a554a7e0ad929ea8e3109ca385481828a5202a3cc23528f156ae2f788b2a75b17ec9d653278ef64c9aaacc49b25f5553e0b19558aa8f113cad5542b823250aaa48c24b2a8d510e0af9442a88318dcaa7541f8d925242667c6ad199d23de37688f6a7770924a0f48e58c064eea46ec13f11c923363c088dc91871ef4466412382b6048a41cc03d11850b6606982d9288220e2afdc0e32bf554f6045953caa1b056ca1f4003808a000a4fac43713e94d96071950ca6971dc49b251d7886e4d2a70ac6af1c2907b60f691d6a3a710dc8e951c5807e4712a5ac3a3296a4792b09c25507460deab08c7930ced576618495d8a3b7476c9cc560f85c64f829c5c5f9271558363c6922a91e70ed4479525d849a4972b05c249041d219e0a283d30a8a0fac4338592ac132384422834aac0f10c407087deac0b03bc05956038ede1992b00c4410b7957fe21c8493083957f6293852f0eb157ee04587352bf31c2406143618f3e0d82afbc047028a1fb29e5c20f27960842afac7690cc10afe13482bf25cd57ce074849b262157c635884aaabdf)) (q (ReplayFast.packedGroup 6 0x2372281c0ad0a2a5cf440e85030eba1d7c66a96c902de569c5d44503903a0e8c197890122da240c458890511761b943bf83030f7a173c5028a0102de569c1c18ba90d361a9412d82592d9249bc66a85050a0650bc34687dd2dc9207618183a3065e24048b6881d06fb05bc1be481d8b9e2f8a28ac0ad06ea20742e78514903b0e8c197890122da5b545b1472b8a6a14e42d483fa8d1f4fa42e240adae7e02b46958d1907461dfc181837502de569c5e38b3b103a45bc2fd93ad120a24049c28399117a45b43b98b7307060b7c12e869b0d4e17440ce94950b8a323cadc8d3509ee1cac36f8d01051e16640fc853107c6196a056c5112da602b4181816f2b4e2ed4175868f1a4e1b548fb8b6b292a09749678bef051e49441ab8761072e20fa347c16f2b4e2ed41758a43147e0e8c3bf83030f7a190c3ae91f716d61b6412e828f03f24b3c92889051206240445e926f22da141428183830d36096c12c85d10d1d47de1d1839922de2caa056d6d307461dfc90a80ad05ea1b6495296f32e0a4c9c8fb890122da5b5c9c48397170645ccb9353278db20bd495283a30f861dfc1ba96ed2e0a0d4c8fb890311625b5c5df93272e4e2f1427086f72c755b5e0b795a6a42b4854b6940ad86ea05bcad38b4702ee41b46f08de3034a0674769905103ca02b290ac77f2e6e20761d19251242a5c4c2ed85f30bf62c5457e881d16715b4e68683a30f860dd4b69890122da5c0c9c483972e022fb2b69c3a30efe5b5c5d88b212dfa2fb41ab87612da55bf63e183752e065bf2ba1ccdd2c3e2ea2ba0c2f50db24a92b9fd2bd2e7a173c6668ce318e205bc27086d72b4e48b45d4573d86ea145466548e39162238ab9dc6b908ed5b863ae830306ae07f4a5083952dc22152471c6430eba238cb9957398ec25522a57c90122da5b5448188b1108e21041d1877f06060d5c3b08397295e0c7c9b6834b069a50d418e858711ba080440744c587460cbc48288bd12061dfc18187bd0c861d74a46942f1a52507c93780e106b60d6426283d5267d5cde480916d2da95cd60b58b1cae67507ca5d83e30afe14c2b98c1a5033a3b5aa5dc75d297552be1d1877f06060d5c3b083970f4a22c4a574c638976130463156538dae138421f965329955cbe21e8530ae5b2c840948cf0ae57046c042468f8fba195432d88610d1e0fa2b94c3e30a715c9e2e896f317415c965b485d116b54e261d19388907f07e441f561b8db20bd414695df2c355c8e12e828eac370a3ca19963a840307ac10052d1a5a249428b7c73322de586a453c60119e11a7e924890910b2229c27e85f30f9a1a7c2e2572182523fb2b84c4e12e115c7e2bb879723a55c768e98536a97f166431d481d8a0e1664a5f4201904a207410e932704012d9e0b78b66ae37130469456d18df65b42b8cc5d52d555c5e27092c2a7134e240b7816b16415c562e78becae271bc42fb87ccae231bc42fe87ccae0b1bccb82570f84ba0b1ab86c39717055c2e03d807906e55c2636b922cae0f18ecb00863cae0b1bc45d256f38db23b8ab76c3bb078d145628a96f285630f3c15883c88a2b5bb428a56ff89c21c92b7cc6f70cf55b4e1d183030dfa0bac59096f916d21b6412e92a5052632a439a88e5058e240c10b96d2adf30e8c18194a1072a2154924884112120c7447281fd1952344c36a92a4addb5aacb7c96ff1a31460e6788bb12dda190c3228d131a2e1b543b887e10cc21bdc8c1944523ae19eaa25c64528964aba209c7970dee104c33b56ff87461f0cb7f9703946a28c40f181e5164205dc0b5907720da37846f183c107760e6437e8b692c761b64b0e825d09ae49dc96c91c3058d5c061d187c32dff2c84b7eca35146205ac0bb96fd20ee41b41b3836507760e6493b86fd2c762da2b7ec3cf07925bee17583baadf30e8c18185131a260e8c197890122da5b540f08b68adef5b545b4451597da0e5c28a56f58dca1bc457c55a78de6569ab79c5cf189552f613094bcade31e5c2bb53f786ae4fda102c6d50ee2081273ac687043239d213dc25305a209eab77c16f16315bb612b83030efe1d7c27c926f10aa230c0c8837aad5b1d7cb5656eb820e04eab74c32b079d5b9e36c871eacef17d4b3b56e58f421c4c38a835b06b2581ab71c6b9058d58d63469634adc3210418e56df8d56517423b843d09e55b7603c82fcadb70c1419d80ff292d5b660b081e6adaf0eb4b5756c985be525234ed6c9065d14561ab83a306061de43de94af0d3a1452b6ac3992c21144e289832eada7211c1a547f38dda1fcab68c4cf246558feb1f888ea9671a1c461926b255d23e612988f8a92b0974a4a4f858d1a52cca0f4445888a3e128f9d1f3055519be10c866eacef0e8418187bd09f605c4b3b85c50d4e1a8c46488f0acef0e8418181712ced48be3bc922ea5431b9495056cf85d64aea414c2f5257509e64148278aaeb0234aba522d85d648b28bfc6eb22fd50d61d386f304ae50d2b66c09902e50c4e32a83130f45144e34686430ef21ee43af8905120622f4458851324dd4f6e36793db03f25b2eaef871ea313462445b568382e21ef49f1967710aa5a0c2e256c9920245b4a50569388925a4ab63c7d50fae1c1430856c585ea0f2ab61c2eb05855b0635d8292ad7f1b548c156bd8db20a4ab5dc5f31615348e3468d22aa570914a9556b981ca) (q (ReplayFast.packedGroup 6 0x4f6aa92c2f50e4952be12b9692a95b1e2cb3b51e5ac7e154a464c7b9060623248f254ab8cfe2cdaa4ad4950eda3472a4ac76d0ee6173c67247cb8dca1f2a153c2d1054d524633f88f6a6931ef418181290f164d228ccc1292331232e3c388caa8cb03d427748358cfe20d2a25c73b232d500e1da91d10d761f6a9c4c7070fa933860a187ea8f8b1bc42fb87c499ab1dc43b98cd50b9e344a66cc905120622f4458938899a32abc1688a9898a7309c34e8c52991b3344670868119b131b66468c6ca7d7338c672868d19a94fa6343867f1a714f4e2d593ad8ed61ec232fc7690df21e3432f53898ef25ab29b6c70509494d9e252935f8876106a9adc2f52d794936a0a8ed28cbf1b54ab392d30cbe1c7492687aea673024c0be53359f0206bc81e53278ef21f1298cc76f0cc14b460b180850876110425352cf8a0e16742bb41f3848a07cc1568222a53721e4245482190162084a32528d827204cc3c88108a4f7056c8dc526b861a0e4a928c8030225493e2b084a6a44b008c03c811c9dcf1a0410c8ee6a42b099c9af520b86fa000402d46a58dae1a928fbc7c12449188e06a862286c309041b046078386181a8f9c7832e21479e36b96a4a39b1b449f541f183e252428d7c75d2669460e16f9722a2df1b5c38f4e8f8d0234da725c50124d619ba558c25723ce1402449c3a115611f963f2889290a707640b585ed1186214c8ca46a589c21c8a1c0c8a3115249bc92486a5070136fe21f85bc9a6b095cb3c85008d3b14fc34e875f0a221dfc3cd83030f7a34d427c85831b7e0d5cb2788ef11c2392c74781652c9a0dca6dfc53f2e2934d634e8d2697e70e545bd453fae321a74693853f0bb62fcc48ac5cf164114fe34e8d2709f224543af87bd269a4c0c2e7853f17620e7c8c14d278b9e33c25f9c58309f21a743af877f06061ef40948bf297eb04a48164bf3a806222c4708e8f270e36fa519c08114652f8e12483ce97bb1a1c3408bf2977f551417a94fc97430e841c14a4386060e840d38382947f1a34a5d94ad107d28ce03c84ee8d3b245434e8a05888a5c6234ed7190b9e24543ca860b26ce1f5c914934d25f20e74370869c922b02b4471c5cf1a4120fe37384bb0e2520d63718712903b08648f9961e8fbb493c41a47398efe1a1c337933924f51a7668c8b211a2e32a45d880b70cde095c10c91f28a7f1dfc18187bd1a32345c29f8bb08d1f1efc3ca87590afa47340ac89148a7f1a1ca25450386ca471a280c3032535111630594aa87ab095c1bd435987ae0fea197d16d24121a3a12cc76f03e902b6056861b25a202b4480825922da172cb7b431f8dca1c4a18ec6f108890966181877f015a0f54056861b25a20c0c3bf83a3015a0c7429f875d0c860b7c12e87bd12060d64197926f09ee0c7c36f93ef0a0a0964262c5cb2b49096612e86fd25ae1b7c1478207052602acb3987732bd611a412c431fa5860c0c3bf83a3015a0c7429f8903108e0c7c26285050db20d64197890122da241445e85010a05131605683a306065c6c28989c3098914fe2e58d128a031dfc16f825d0526558437e82c7042e0d2c1a9828f234a081ca89934f0ee659cc28095eb0e8a1d440778677066e10e4b9545058b963462280c2df04ba0a4cab0828f0efe140428286490e0646bcaa28217015e0d2c075835305611416b2f93ef2cfd140e16f825d051e07e42eb8c8315de1d7432a816b26b51406ab086fd0e420b1c07791a5015e1924aa2431d86061dfc056831d07ab14041ea95a68a03172c5d84359920622c442380ad07461dfc18183570ec255241a58235295d0c7605696c9063a0cbe2e58bec863b1b7412e82df051e07e4056861b06060d5c18e890325a10c763b08841072e0c7212cc53909be5caa100c6fb27a502b61d1877f060602b41978903108e22c412c83570ec21a74aa4834d04020d2a12cc259074602b4197890122da0d64b6a8b6a86b30964686825917de28fcb5583030efe0e8c056832f1206211c18f83591a4e5b24b6b8bb486fb0514946435b897e121a18fc049008e0d4212cc31f04b2140c1be80ac86b30e8c19789031162241445e877f06061ef4321875d291a50bc694941f297649bc070835b06b210b427e805a86fb0e8c197890122da241445e89030efe0c0c3de816f06fa569c1c182510d4e14043b988e30a0a1b7c8b99525177e296c16f828f0526081c10180a90156486c28a85a9241514563b985310a6a0fc4b95450582de0cbc480916d06fa0e0c12886a70a021dcc48288bd12061ef447185d119065b245d04501865e240490485010b8a174427b84fd17ba2f9c36f859927de4c645fa45018bf62afa18fc2590a0602b41d1832f120245b448288bd12061dfc18187bd2daa0df45a697250ee6238c97e8b6c84b3141428180ad063e1dcc1d1832f1206241445e877f06061ef412c83d517625b244718d1287ab0644a1a42598a0a02b4281831f0a220e8c197890122da240c4588905117a1dfc18187bd2b4e0e0c352825b04b228cc5178bb12d92344c3ae948d285e34a4a0f94bb24de03841ad835907aa10b402d96070a021f72282c0ad07460cbc480916d2ded0c7e1d1832f120245b4b6a8bed0ec20e8c1978903108e0c0c3bf835706960d34458954904031a4c48188b10f4a24048b68841072e4db4a1a831d0e720c7c100853f101e) (ReplayFast.packedGroup 6 0x10e424a84ef091a1b1a817c0532a852e3eb8583c4959f2b3c1d783ad15592b3e5c783b1159d3ee6921963705550aa6181919885470aa435082a291db1bbc4764f6387424e52694c1931de13356061933327412b660d48f6a8d3f504c1e643838be613f434f832f0706240435087cc958b13f4b334a3f8872106a0bcc3b702f12816094926893271e1c44448f58f021f32479c257273240bc8b2437f84ae0dfa477c3a329b523b61cf8501043240bc15248e3861609ac1c948d1a04206bc7b348898dda47aa191c76702220c8a40ec1212a0e505a3b9c6f911e51ce636f91bc8c5f59ac1828fb9263645ccb36453f811a00ba0eec1d1060a5acca6c41db95b21a7456241d1a92a1dcc0ed858303ba1df43ad87390f4223b4444853f0bea209c477920903a21cec3178c0b2d1e171c60995ad23f514fe56894950ee614fc3178ae48e733354a4a868d03b614f40e8873b2b4a238c37c96d1299618443e941dd83ba5c643b941dd83ba074439d92e9195107760e881dd0eb63354a4a877303b6160c27c86430e762c842ff8c1f2692534462541dd99aa52543b981db0b0613e43be8d19297623b44448b210bfe4edc60f41dba92a1dcc40e96ab11a233540ee869d0e72304c34e898f13262b440ed8c1e8e7334a497c81d083bb52543b9881d2d5634a40e88cd506221d6c39d87391816264c4c78ad129a2500c617860f03b91ce6a4a87731a52074439c88f5140a236247ac773103a5aac0e8873b29a2171c68c4739a92a1dfc3b9881d0da25aac69488d103a2335439d86c90d1a1ba439c8a3f297623d445d871505a23d8ca0183b50c1e4d5c5b04f639a5230f49f68c54903b34a446882990ee60744a4a8cd50e76111430594030fa64d343eb86ab0d760e7446c881d0d1a1a7462a8e7504322d5c86e91c3045134a6a4a87730c5e20fa56dcf5f202e06bc847481d8d924be43218c0b15a2304c40e8c1e91c71dcc0e894952b82236246fcadb0d3a2b1a41fc83f18352366617869d18ad07760ee8c1291a31dcc0e894950e76465c5c8869d2b822e6241fc69d188520763de87a683bb17b42c6868d03b91e9e2fc8171089252bc42b88a5096f12dc9f147738ee6305c3b9862f187e0c0c41f8ba9073e52543bf82572ace074466a875b0e762c149748c970dea02dc40e8cdd269a176c3058ccb198e50b4b4141db8bda0e940b884490fc6076c42b88a50f4d12de39b85c483b7076c05b86f508920e9412b87bd0c86477443c94af0baa4e64155938b0d9208c425b9166907f512c0e847e382e211248ca8813241245b43d3c5c50e6e49b2329c77d080a1bb4468462fab8207463b981d111c633a22eac6430ba90f9636c960e83bb1b2441f84bb11b2237c45788b10fc6194c32a87a70c5e0f9411c81db03ba1faa471c1d111c53366362846e999b47748f74cbd98be1a7461b4cab8bda32aa0e8c1d1197a17dc2fd85f3292a335457e8ad1162a02b499e87c727da24147b18b38997b32f40e8949519aa2c8460f8bb10c02180c3e38cf1195224149f692472c3e345a65ed49527820de2468c681296122ce47e87c6907720ec58185f3160120ee2fd860119791f268aa863721511cce270864086f30de462546d18b1a5aaa289c51318ad175636891ec83f30ec456841d183a21dcc95e41d183f2173c66a949503f21ccc0e88d190baa312a399ccd9245d17563e48c7919aa1b44a4a85d503f25aac3bc875b183e2c844598905120622f4458969d0d021ccc68b47c983f21754b558b6904c259ac36c954905ea0794149808d2dfe02ba399c6f729950746a4a80ad03a22b422c7c57f096219020e8c3a903a24ff4a4a41d183a224048b68733292a0de60568c1e83a307e40e883990b9e2da20e8d495015a0de469481d7292a17540fc96ab06f21f2436c92a50eb63354666877910764f9c48288bd27b6241c40a829911a205ac2e795b703a2163c633483ba92a0de4056883b172134a6aa488288f930e641bc82f50f92525241dd6f310530e645a9458f905232a405b8bb086f33354a4a81f906f2163ca10851329290de666a949511a202b41bc948d185d0de6a4a81f90eb60c4466a88d106f2144e0568c2e86f302b43bc922f0d921b94289942f1a5224141bc823d236e0384b1a9629109a20ec16b4ccda92a2d8e0568ad091a302b41d48ad08f9302b45a94771a8a61db636f846e83f31dcca4a81f9187e19660568c1683f31dcc66a94950eda09849ab839d0ee2338c2ea88d1292a1de49ab839d0f92241445e86d90ee6333466a875b09c20bd4b1381f90e421ae437b846f19ba0f8c340865891a31db43b98cd5292a09849ab839d0ee2338cb3585d5199a1b6417a95252c5a0a4a3b8d22f0dca4fbc48286df2c5631c23b6d49519aa1dc43b6877316c61b444688ce327d648bc372890511761c5416893c11751234666a877316c61b4458285d5199a52543bc87b90c864f045d486f327ce0ec41298c17120a23448ee92472e861bdcad3877310521a949cf8c96ab4f31c42238ccaab4b1dcc96145d58baa186cab3c7732b6915462c38550a8431de4917942129754cf657293c1155d479e2ea8b0486ff0e941bf482990525c2427086d70ee21dcc39f873d0df6575495d82fb267a27d4b2891e6aa931d0439f873d0e761b6417a83cf064a5b2a5cbcb8f07462e5a9edc6d905ea))))) (q (q (q (ReplayFast.packedGroup 6 0x32949ec85db2b921d1c35a87d324b60af2652cc8b0c92347c8e98ca5090a2fdc6f94d1f887a191c32583fb0bb6322c05a87470d6a1af43a98649095e13448f1857702a6079c674cd59034a37b2652c5db2b92335c64d8ca50bea2bd266bc5cb195132f62ed86bd1ce602d435a86ad0c9212ac23a91d3197a319a630cc610ba2329265ec481090a39da633cca90ba2319a63dc5cd164131e63a3875318bf013c0298578928f0d244a34c31809a4f1a616d40529f5309e0af8bfb888216fa5fbc15b25ed2de607e920096eb5a248d34b6f8b96174463d4b35804651ea541c5d718f10d560268354947f19243258a3e8da303940f345958b221b442ca453f8c9a192c01d853e94df0914159920c92e30adc99948998eaa1cfc19b95208ac71a0433f8d4885b3158c0d381a91ae10af644c8e4d12e20af41a086490c9a29bc16c8e9a93bb0d246d742bd857a25c644c87470e7e1ebc3248c2d0c8e309ca0b8c3492cb19243268245044d1a0e4ee8dea8ac7369c0dd8d7686ab00f4326864b012603fc01742d991321d1c356873f1dc61ebc69942bd95062dd44b28e51057a1d5435f83911132390416c83570e8e1924326873f264608ac5e587b11c36515c5bc42d991320b643aa932317090b663aa8e410c921cfc19a8337234a2dba15ec8990eaa1cfc15e8db105b21cbc19b42d985b2300a15ec2d9113239043aa86470c92193439f8047068a050c70d822704560af48d191a5045a35ec71783351cb2034c4b88bf717f61a0c98e42d991323904324864d06220d542b18e1b044e08ac15e91a3234a01fc6bd8e2f1b2a39649978db105b246e46e742d98c8e02240dd82d90cfe2cd22b1c8991c820d5c18886470c9a0d146d88563026601fc0a982131b2d158e18888991c821d1c323864d0e7e03f40828d971b9e084c72c80830cd6394c2b187b31682347c0b88c5c92cb25945418755179a4c8c5f9cc03072e317a5accc5f17e6300a4b2ca8311321d5439f833512ca30c45ac839916f52d665e687552646498c5ac4c539b5636f43358db49863192439f88990eaa0cd48d283370d7e081c61894a307221cbc6298c5998be05ac5a14c539b9236941a28dcc98630b7c5e649658c92469435a86bf0c8e1934036804d12ca084416f82c693bb27746f34b6f8e5e2dba5bcc3451b612dd63248d4696df36c41a28e1a9507192454182191a8d2a0e324864d053229be1158e2a933332f467448999d3634ec35a86bf0c8e1ab43248d3d1332226438f8d331a8230c41b482192756380c1478b749133266469e83530d7e1d5432482cf077a0e2c53788991a8230c462c87890dde0e7cb1c4899849a22640b283730d5a1ad438e848308822a2492c4a6f849a22640b286b50eaa191c35686490e7e0da4b598d330e3a0bec22092591506297a4ccc89902ca1ad43aa86ad0e7e26641268a6f06d25acc699871d1dc60bec2208965010929be3aa86bf077a0e2ca908a6e93331ab435a871f1a7a353244cc7470e7e1eb4aa188990c9a191c35686b50e3e0be417a82110eaa1afc1de838b0e7e1c743a387ad1c263a6c5b78cd71cb609dc6b68c5325560d9ca998e3091331d5435f86ad0d6a1c7c1de838b0e3a03d417a82f90e7e3b8c3a387ad0ea6552429b88991332137c74d8b6f16f202949318d5e933334ec8e380531331552635686b50e3a1c7c07a82f91dc634ec3a986470c92192c39f843d07f614d4b6891c708322662aa1cd331d353a3eaa18e769cdb39b46f94d339a66191c3248d491d1e3502a13d427086a10cc7415427a84e3a32aa1ce870cd6388a736cde70cd637f2705d5431d3534ee324864d2a05314e6298d3a99bf39b43288e0a99af191c3248cdf19ad550e715866b1cfd34f632386491a7938c674d8e730ca2384a69bce311c6d2dd669b8b7517fd53661e1864094df191c5e68c0318be0b7ca6c49998c92013c4cc8a6f12ca361c10c8a251c4a36ac2a28e20a9632dec931c39918bd3216aa991a696e3498c0c981811b152dbe323864916e22dba5bcc6470c922de464252aba962300a51cca391b4535ce6d28d73035e370a931d2ab1b19226635a87530d5a1cfc44c96b49c3f21ac2034df188d20fea673c6470c9a00fc12492630421158e324864b0ac6106a649ce030ca2387a645c52b1a892de66458c9296e32de43408b70950729bc3408a8299bf337c3408ce69bcb37c46f24d3dac9234f2a6cd4b116f60e5470354b19a7a07f45bd4bfb8c8e19245fb867f17f538c66c9851d1c6134ce3248d329a8b10fcade4d339a661a3433f8d449a67191c3248d331a7552563888e3aa89709241084b7583fa2dd2a17c6bd0ea6191c356864b0e7e10f421f84750a6a0ffaa0bc6811d3538160828e04a807110427953fd8d661aec38f52e183a25acc97053ef8c161f5a9f5d3db20a2063c76e53db830a066c76953b7a76e3eac0cd8eb8a76f065c9db5261888249829dbc1a11db94e8635595f0a73f0e6c4b751538c5618a48a953958da21e929a4c59d0f594c9e26684a6a6373df4242914aa5cb45548a7847f1f014af6382844b095d48e637d8053009a112c91c52698de24c9a8f6c6ff0f26234a8f5c68725ca42aa8e1c43b088212928dec04f00a615f24ecc9db13b200ba8ccc74b2c81465636f949ca2e70ec4adb51658a82151481e4495815e02cc36c9544891b) (ReplayFast.packedGroup 6 0x390c117824d02ba498473149f581ee38747108343045e3864712824d2b1908763268647277600ec03080cd06920d147048e4303d609340ae821d010a39a421c866b1cbd086e10d812a92e32034437840687ff037471d413d87fe065c739813d1916368a489c4252469244621492349067191c3268e17277620ca487c0e712e122160739310827b0ffc0cd8d6d07fe39cc674813d01be067472a413d9ce61d4c39f813d0a6a56f4037864713ea33a41ff80410c4a545c44195290ea6509c52987470c8e192429f8579231a221467e8cff143a1a14340959a910b220c0cb8dba9107065c6ce45978e8e1cfc65f87ad198904f609e8e7319d20ffc35a86bd11060d54a1f853f0ae214440298c792a2612a422b85971b062f3c69289cc8b2f014c29f8d7b284e294c2cb890d121e221444f84cb1d0639dc6db85450b21243e021864712221a04345890f00c9244602186470c92292c488869100c9243632386490d1a1a1c525459780a614fc6bd942714a62434442889f0b2e3a0c6bf8e7908fe1322486c6bd0d6a014c2548051008614fc6bd94270d5a19246c587211c2e01944868913122235647474d8b8a7e35ec323864d277620cc032819d006e381a3ffc1850ffd2de60278b78985b4eec19a488387fe362c3ffc19d1b9d04f67398ce9284e0ffc52980410ea6191c326864b0e7e020403f806b00f204f4ade83fb0a2a144429a811700aa4c94a3b821307fe075c739804111061ffc0c28dd91b8e30b46d247ff830a1ffa6cac1851bad363621884c924ca16426c5c18507fd35ee0a781411b7135c62a2805a9ab31c446bc847f1c65318606f8e6e979f3a347388e7c93bb38644ee8e42849f08ac12747ff9bb2377c3cf8dcc8e5703ec0de837c893f03ec1be440d87322f3a1ffc40d1bfe39cc6b886470c960ffc90f87ff1ab20fea1ffc49f1b0a1ad407283ff2ac2022ca9e923301860b7c96d86b50d7e35ec3958d4915020efc71c82c48e57525474d43ff8d5a1cfc35e87530c8e192c23a83ff18c21caa6b8ce73087a56f43a9849f0e7e14d46748d8518c30d546304d598d7a1ab407994ec893f127c252c6371a75127e645849f1a8a1ad435e86ad0c9211d46b886330b32478c2528d589ae303ac6994d598e6a3612692ce8708fe39f22f5c47b0bd632ca66dc63517ed335e31a81e68fff1ffc0f34cb18c6e34ca652c60b03cd127e3a986470c961cfc1ff8ca507f5103624f840d1b8606446f6440d893e10346304c9b9d3652547444c958d6a1ab438e4c6198c206440c78d5e98c3355c0d28dce8fff01043a986470c96020403f806b00f2058cade87ff07f5188e31a92f6881b02d473986b50d7a191c324864b01d633a420691d3086e478c25583fb0c12285463081e6881b127c2068d591ba9103624f86231ce61af467486b5016a12a46b8840d0c66335c658440d8d7a33a435a80b5095235c4633840d1af531860208753010201fc03595bd0fff14543ff440d884a035422b86bd19d21ad405a84a90e8e1afc324864d18c256f4041921f0c36132496d88811972217c54083c3077e1f541648619044a14f4705840c98c303ac3a986bf0e7e0fc429a815b25b632e45409511078623ec011955306ca04723ffc7530e7e0fc429a815b2aaa0472311c6bd1ce633a435a80b5095235c46308c951916326c311845718cd188e3a987470ae61af435a80b509521ffc73b8e7919b645a431147ff8ffe3a0c2a085c319311ffe0e180d51a4a1ffc442861f2aa1326e3a987470ae61af435a80b5095237646ea8dd70a82187c31c8c9a992b39cc6308ce91ae2191c3258c95087e0fec22b8d8d1b16068c6e74d8d8386062c6cd8d9901aa187c21295e31a49325639f87470ea615cc29a8c951b3a062c6ec4c958d7a1ad405a84a91b1a37546eb8d8b0a3632526c6c6bd0d6a02d4254818b0b8636642a08c9898c3376c630818b1b3d31866ed8e7b19d23a1421280d50e8e1d4c35e86b5016a12a46b88c8b0ae63a2c3138cdb0ffe2214264845718c1336e06a95412876336a630ce851d16189c31c8c609ae333a46b88e889af733a47444d718c9211ec8e9847f1cfd35660c88e529a8f1d4c39f853499d3191c325843d1be1127e24f8ce90e8e351c29f8e730d6a1af405a808d2b0a12ac6b88d590fa60af26b8cd9f0346395a6acc6491ce6474c3a387530afa496a6a3cda3034235b2339d285250219ca32ec65d1a8e15042a18db49a8f39e42a58db89a7b05549fc453f809e041429f4ce9893e39cc3a986470c961cfc674843d2b7a0fec29a84691a7a35066c681a11ab134f63188d3b81e634ce0b181e699d3127c73987530c8e1cfc6ff8ce9142a14d44fa4ce99a6634ec90f8ce92b7934ee3a9873f0c6614d4ade806f285e14fc0828dc09a671af435a80b509521d1c3a9812519d235142bc8e7f1d1211fc7488545194133a63a986470c961cfc67483fb0a6a1af4356863302c611d468fc0eb03cd33a63a9873f194b10fc29a449f9ce63294674849f0c8e192c68f8d3307f5347e64580b50d6a1af421b84a90e8e1ad43a98177297218643978578893f33a407f8d33093e347a699c0ff0d5a59140ba4ce98c8e192c21e83fb08d233a468fcd69034a395a674cce90c6a37fa674cbf719d132f60ad81e6994b329495f8570994b39cc64586470d5a192c65e843d07f6)) (q (ReplayFast.packedGroup 6 0x1d4c39f85312b3d054e00e811c80b31e7c02c400d82a60ffc0b08061001a00ec066813d07c61d4c35f86ad0e7e07ac31b8531043e544408f828f003a008c126919b015d087e3a383ff00c2054c0f5813d07c61cfc3a986370a6207fc2bc87470d6a18d43e982bd0c6e028c41d8e9683d704f41f187530d7e1ab439f83c3051e544429c959e82a70ffc0b08061001a033409e83e30ea61cfc8d3801b0046054c29c8531023a11042814153ab3e00340309605019a469c00d953d07fe00ec26e88d51b0a034c71d406180c204f41f186bd0ea61ab439f846f0a724b0a051c13d07c628e2030c00d07fe028c35686bd027a0f8c0668061004611bc057406182b61d54323864d0e7e018408e8c2d02a5028e1ff800d014601841e18153aa3e35e406a8e34814754441ff800d019a1afc01183c311f5018601d864d0c9630c2006cd6d01b20d5429f840903d628fc0068e331b5a036471b8545026237a40668cbd01b2033c6bc80cd027a0f8c6c98d37030e028c6e5953708f64c42006c4090a7e07ac51f8d6d019e04c4066813d07c6191c3248153001a25941e18da71aee37dc6fe8de71cda37cc1a485451bde33ec15b8de5266654445b8400d82a635b40678131001a29bc1e18d76801b054c204853f03d628fc098805f00c6018409e8383078637dc6f38e6d1be60f4c2a2840b2b0621cc006821e8707054c09883c31b4d054e204853f03d628fc09880cd12ca15cc0a987470e7e1ecc2be8dea82a725943a3873f0f6607ac51f81531502191c3248c25185230641c18bce8afb19246fb8dfd1cda1e7c614415391321d1c39f87b303d628fc5408c1902a619722b9c9650d0615cc6e083451c5515ce4b283c113b907ae3a3875303d615e2204c4091ad914fe1aa80cd1a660ffe0988dfe86ab35b406c80cf01b604c409e83e30d7a1ab4324835507fe102431b8a3f0c62369c6bb8de91be637e4537854b08be39b423b8c748813036c74443ff9d121d1c3a986370c6235dc204857c86ab35b406d87470ea60d542bc85770c12087474443559ada03640678131027a0f8c3a9873f06aa14fc31287db0ae60ffc6d347db827a19246fb8d7f1c6e18d4537865d284a117c63a4625827a0f8c2cbc6bd0d5a11da2b9c61b01b2033c098805f00c604f432386490ae635dc6f48df314de0f4c2a28e6d081631d467d886b07ce22542c84573827a0f8c3a9873f07ff18d432e83fe8a7f0d546b680db027a0f8c35e86ad08e636dc73b8e830a8a3a0c09e83e30ea61cfc1ffc53108be146463443558c3635b406780db00c604f41f186bd0ea61ab4324864b0e7e28fc20f84731b6e35f47418e8709423a142a183ff1bae0d5429b8d9b0a3a165a0ffc63703fd0ffe2a1813d0c8e03ec0df837d161a0f9c57541ff947e07ae21c8d8682a7056c66b413180c6033409e80d701a20ffc09895151aa229bc6b58d5d0812358c1e9866b02a635540f58d5701f6069c0ff840b10ea46ca0ffc4091ac604f41f186bd0a9615146b48d67093618c4220952c83d704f42048d6307a60d54af98d531ad206cc2a5958111b9054e06b813107fe54546b580d11aa229bc6ae84091ac619ac0f5804d1c0a054a0f5c13d0c8e192401f81ff1491054e09880d707fe03446a88a6f1aba54546b584091ac619ac026813d0e8e1d4c35f87550c8e19246ab81eb007a054c6af839118aa0ddc6b082b7287655642b98d6924c206b41248b2f03ff19446ad41eb81ae04c46ab817f1aa504c61ff80df026231840268a6f1caa388c0f5853f0c9a191c9dd8e0d0ae2366c0ff826f2bcd14fe06f81311b2907ae06f81310c9a0ffc32393bb1c1a31845378e2303d6022c03080cd103614fc6db881f0c4a0d1473083bd1c8d14fe01d853f16f2545a312c061019a0d2440f413181a236140988409892e0872098c3ff026204f402685710ea657cc29f803b14de193432393bb0e8e19242be8625032e36246cf8d8f1b223664328866b0a9633ea1c1c13d07c6337c3358c9284431e141818382843b192432595c68263022c098924507fd04c610e803b011604c46de8ddf16f205fc6d041318c9a0ffc32393bb011611ec24d849712e2033411081ad02610886537813d0e8e1ad435f87550c9237246e38dd5081207ac629866b10e61f6c1c98dd118aa209415e83a728f104c632683ff0c8e4eec045821d08f6126c24b89710eaa1d1c5378061019a04f41f186b50d7e19245298c530fb60e4c15e80c3053204c4649865119be1024704866b10e6315441283a3044104c624b849b009a00ec04592010e8e1d4c3238b1b0be617845868b250ae604c4266926105ba5022629c2b70185294e09e86470c9236a462986510b8634424b8c3ff14de033409e86470c92389c7078ddb1cf63a544b886510cd62cba4b8c1ab01860adc732421d843a069c0d987350936376a10ec3ff0116013401d920101ee29bc02f8063019a04f410e80c708f6126c24b8a531c4e38841e9854b12e204b2529c7530eaa049408780f707fe017c0668a53236604ac32e83452b1a0934724854b1c89294e031880d10de061409e8ddb2abe37524fac3d3080d087632683ff0c8e4eec045804d007648043a98755024a043c537806105320adc4fa880f030a20946e48dc7043a56424fac0f707fe29bc026805f019a46cc095853d147e27d41a483451cbe) (ReplayFast.packedGroup 6 0x24cc00a8013076a26444d6817d0e51247601889610dd21c143ec839d076a26444d6891d269a29aa48ec7892c7123be3c692e900ee00642c6841900e6005430585a329b9163600c80770b19236e477896f09061aac01d803f11b6081448e8a87128253cc1ca89ac923b264403a8031002e088c954804125de00ec01f88db12c2250452c90ad14d5246e0fe8ffe91df01d40398373007600fc46d8015002605d447787db007a00ec7768fbd030e418a477d39f128123b61028a869193438c775827721652266018801700ea088cb3d485184ae23b2328c651113101860308f731eea11f47b846518d1a1a04530458d8dfe1e4c9a6860b082e19da2b9c1a11dd5081601e803f10a225bc48d86510ae600c4038803f00ea081417e90b2840b081453c857314e620ec01f8041124e5a4452c42058ca200f401f820511923ec2102c0710ae600c403a891d05fa163452c876514e61b2448d865110761bcc01d803f13221e143e388ef120a26b445e88bb040a196c38b8edf08b62712464c91d0ca220ec01f831711920ef44c883ad2181247648d8651007e42ca48dc57314e6235e459883a8ca315cc539883b0ca222ce16782d11245194648d803d007e4a642b98a73123624744a0858d14b21b2401e80411166235c34986511fa20c6c88d491d923607f452c87691239246e01d8a7912363bacb39894104ee438a48dc57314e620ec49c8a591236523249cc0710ae600c403a82fd007e0104b4849278ec2584c4c84923ace6250248ec03f00821992459c83b1166264248dc3ad1321232601e803f21720c6c7e14573807a00fc2b9896f10a30744199918513220da44d680ad14f115ce2b9885106224e7a2b9c8c90ae62962477c30128692326464896f10a207f401f90be919320ec42882530de61f244c893b11359214601d803f11b6250241dc03112c1081601d803f04c253da033c067002a004c00c820490371bdcb4a45738daa15ca3e4c03d007e15f60e891848ae700fc02086628a7f0bfc43942918ed2199a088c63108f100c60189227002a004c0ba4031935a264429f8111128215cc01887630c86206c1488785007a00fc12a896f072a07f446487c90a2e3eb2018c57d0061044629f8573007a0054009881b107624e40bd893d02220e5c0b78f9890770a4447797370521206e94a80308f9325044b79611231245aa333c03f00821b6c33346938dca1c522c6c03f00821632312c03d007620ec76a8fa5007a00ecb46457d808229649778a728ae715cc5018851006115ce52085cb146100c60188a0314f21a0c9e087db00ea01cc1b9896f007a04447e1403180621744518450394b21a3453941478d1a50842e190888063206c148803d007600fc0208031137e45c42b98a508063206c148803f008215f40189603136d00c628887c300e601c401e803b0062006401f804100ea01dc8b8853308f24ab428184b10c6213345268a13082e189478387c922ba3f748a4914f028e035c34994b48afb206c148803d007600fc02089c50ae714cc23c85030c6213342b990c322b915ce3e185730af9206e857803f22e2206c53c8a590d1a29cc36b8ee291331a1c524481b903607443ed807300ea0dcc887481b80e600f402080770a66524c29c42918522206c54348738c8649ca41dc03d007642d240dc81b232d209e0e181bb1ff120967a081bf1e39207e3ab8538903700f4020865d8e761d2429c43b9a08e501c7f9429187724674148458d8ed24d8a148c65d1412206c4a2825d12e6044401e803b007e010416f8fd105221b7436f858d14b9206e32e8a09077225cc088807300e200f401d803f008201d403b917d1d72297c05292930db6272232ed295077116361f389c887730ee42c6865c8f673ac47d281811f3116361dc858d002a004c0b9458d877216344ce89230f6627c403980770b8225fc1d0881b11d627aa40dc073002a04cc4bf89fb0b0e04a41db90268f6725fc0398015260a04dc4f58923025252dc4f7458d94f2163403980772d564c142de881b0d3a1eca40dc073002a04dc01e803b12ea267c48e858302523e3476181871fd51ece01e803b1302160c8418fdb030e3c122c6c073003201dc30d85c10f66207c40d853d082e209c34e897b0b1a4d0c4c4458d8b1a2092413c077003214f420b858d13360edc92989a7104b10148a6481b903623ac4cf481f8f664be440f89810d3a267a40fc7b30b1a206c4d185dd12ea1df4039801525f204dc038807500ee0edc92991a1134e247441381291116409c80483472cf9206e2c6869d130a4bfc48d47b38b8e28b2341c9910d3a26b21dcc683241e01d438383b904ce005c3d982cd24a6089a3edc99112de0d5c53c47b3802a48fa341c99714fe28249e0897306ae01d40398373007a00ecb4b8eaf034a3ef232ec997141229fc34e89b08c4b297c2fe89d284f347341ca82788afb28342fe89ce8ae715cc2f985f113cd15ce51185f7139514fe16f96728a0700f402085990a65102620485fb0c062742204c9210bee249a1acc43706b10ffe01980452a010e0e14e82d686ab01ec03f8cc1234d087ea0d81d1065907fe292852d0eb10186030914308fe44fa030c485090244f2006c3ff00c2003410f81ff0c6a18dc32e813d07c61cfc3a985310e8e1ec42bc8a811a4e331210fc3ff019a34cc0f5c13d07c6))) (q (q (ReplayFast.packedGroup 6 0x2782474c8e914b30eb44c74a538432263a515c2ff064127c61b8836f13e2292432046578ba228aa317c037007219fc32b42958dba0984b35820d0c5e0a5213dc033006e09ea095c1bd02860d0c095956b236d294607f817292e72dbc4b98d0c8027004c817465f8026197a393c0130e4d293600992d08a2b004c28a4201802608022b4c0130ad12926009919a93f3004c4fc4a41802649da51fc01324e128c600995d0945b004caec4a238026497250fc0132999284e00994ce941b004c9aa4a0980264d4a501c01327a127ee00992de93eb004c98349f180264ca24f7c01322ed27ae00992c893cf004c96249e380264a2a4eec0131d01235600988d493a7004c76549cf802649624e5c013242d27260099206938b004c90d402f802600ba042c013010926fe3e08176937705146b849b7a2f626c63a587ae85b700cc13a82da935b0a4c131826102e509ce77a8273217d269e5cb83ad074e30224d1c7532e5204f24cfc7bf2d45264e4c991f123e52676321876505fe23824cdc0130882492a4cbd2d5038e06d47fd412b828604aa4c8c1450a8a11fc6c649898902187c0e484c922d255a2154c3a10551244e07f891291db012c476498587564f52331c1630cc5087e0af821e93030c1497048f3874a23ca4bfc75723311f8e1d287e28ca71d74329497b8f7652ba148c74f052125d63e0921484f3095413c49738b962a0a2f5c7c30bd525c60aa81e691971bb446545238bea4e321edc52307b525be21189f492cb0c1403a49618f2a4fba4aac1d126d5254e0e893588677074419d433783a20cda3bac1d10ee921de2838876929f1ef4b1746a98f761aa24a6c1d1235d252e1d29682813302640ba49458d725b7a4a0c1d12c610d6e373835a863b1ee418e493d83a25b6a49cc75d1f0924ce01c94b4924731bc09e491d83a2525a291c7410a45246607f923e9227056c8dc93c102e523be14295e691db037c48948db839204fc07c854b0016542a46bc8d7213a42a40e68f4291af235c89c81b51f01235e0dc81b71edd22ce27e855327ae21e4447437f82d60dfa41ed22f256a507a19ac5070b3a0cd21c1c231107a0e0a44cc73b0e8215e243bc053009e16743c8857890df40c423f9036907706d40d88f288fcf189c85047db899a4c3c25395fb28b91f26a4384a88673074419c455f8abe4e1a0abc157026604e42b78108894747d425195cc87bb11dc23a843d01d213ca018c6d710364aa43248e152546535401881f307ba53a2341c0132325031696e80c9018a13cc27680950dfa574a333c47b0bd632cc2ef8b228cc7487c2df41ff82be07fc10f44079dde3c243cf8f04817734742e88c9080171fec43780bb0016101a1f5c3d308460faa105c11f005601ec041820b2bd25a2a328d5850a6518960a2861d00b517f6b0280af051255122c6c7c1060a534a281c77d0dce1014343866d10ee121a241c5fd0c062c2219ac76b0a690a460af8525043d08163c8876b269104de16f93df058607b4aef40c79f96064c77a407583a20cd2039c0e92899019e5968ac907462b72020c145025900fe146829303de084a01ec01324ba1eba01dc6d52be900c636b86f709be1c7200cc03908b610ac99f401783a21eba00ac60d082d004e00c87c90082005c4e2803112c226b412b89910076140442b882b2ce6250413e80412ce625040188961135a264401d850110ae491c1028a8700320b44539806714b2004c3c9878d14d6587c53c4013808259cc4a0803112c2081454382d114e619c401d8019007a0054009803f06660efc0b98624807726b4020803b007e0a341cc89408083006403a8041269601cc17a8a7280eb0b3c00b89c50062258400c89410f9226b44c88253073209f43f38500802f0814543801903a2199c0398a730dae120c0638a790df2296401889610076005c01f80750e3e22641128a6b0d021f2417a89ad1322250442882191dce09dc85840c7859e00640e8866700e629cc1028a8700ef1be48b74073806225844598a59006225843748205150e006400b80750f9226b4111899104ae0e7cb3d92b314d501c603b8f82803323b40188073018e00640388960818f00fc02086652c2a198a038c01700ea00c4476807324a608940388077a2760a8486e401991da01cc929891d1246236c32880770032299433f8a5080ef26ec33f89b680e300c40098071026e031c4b7803d007e3d2478b831b1ec901ce49188ed002601c40188137018e236c039803f00ea0ed403b83731076278c4e28a7912661f6c34180b7140645c42818f5c80ef248c4e2801980e201dc09b88db003213cc46b4019932223b403980150266247409b858d11de24e409b8077003210644918031129a252c4aa8919129e0a4420281292066254a49cc13700ee006420c8a6b002601c40188137018e278c4998a1f016e10140948f26924f1aacb9d4923826e278c0188961123a01c403b88db026e115c27780130062031c01f84b512463d1c05b8932924700f47ec896f0636448a46bc03b008211e209bc205150e247446b8136923b236c53941378e0a04dc48e96210fb52476499803112c225bc1ce83b513221f6c4d682ff0f1a48c412b92f90bb628c450f84fd11e21e2c0948729ad06153c42a413791b629cc499803112c201cc00a891d0c1e287c09b872913220eac5fa47299462) (ReplayFast.packedGroup 6 0x31943468c629a1f11ec8eb494f8f16253a684c1431f212e7e84090a3034e40e25cec26925ce0b1a543c70d173a2a1c5cf4cfd80a610dc0424cfb81f606fca844cf98c56455a679c0451e4d33ae07c812e87bf0f7c29c49bb808e26ea674d03f035e3e0a488c1b7035e3e3a1b1c04b1221001601c83631096213443180052469337e21a952299af0a6c14f8f10825703ec0954cc58dba4a4a660c039267d32fe0b1943c99570f0c03a93bb050a0094ab948bf86ca22fa649c5e31955322e0e883290eb131d6866823121bd31be122822286bb55ac1ae45478f06151a634c5870a45239e3d9819911cd31966a484c1097631923e5c7cb245e2b3a29dc4470a7531860c4818d1d551ece76a87b298a73f9c82381af1e6930c661881c1035606f478e4c31877206a40d38f24800f0a740034827904a209c0d381ad1e51236e24288da904b30c4413882498633cb47f081c9209930b6212847d11b52e6e2428b9a985330a422e84591df930a68a2845f1e052326972848108fa3dea139c8c91dc209ca591cf191faa3f742428fc31e323e847c88fb702862c8a612c81b18a9308e1f7802e8d4f08642ff84050d4d303609490049813069476e4bf583163eaa4e9c60d2ab5264e4c984e709d2274c34182f9079908860b88220976f097432386dd0d8d2ece9d487c69747141c2cd8536909303fca0546a7816e1bd49218fb910921a9c94d4b9b819e236a5cbc43504821e7cacd487d884a21f25cac7430eae14c25c6c3d32ac52e1e35b86c109512df635e86b509512de623480ef087a056cac296052a260214013820913f92dc60b185b896df30bc1ab8d48904f06a44134b5d80fe5b725aac7672959064e7cd904703263b325a7cb27195a17e46844ae182de2b82316c62d21012a062608a80965b061c0c08fa696470d148c04b1b8c2618443829620861f51241874b199fba421c58bc17f21512c364f096ef15b927860b5816d188917862f089e1165a33e42fa8d0e95d72bac75a818b1d9d2bae0c781a11f390c8e9c18322959308541b787b48bd7186c2f5430f861e05ea26cc19f03323ea2269c4d909a602124f0c9e119d62c624f0c5fb2d7523f647e8ed72122067c7d348fd93c2065447e4a8da8de4552543cbb3096a2e8a166c6b30d560b1c1de82cc950b421c894818d1e0d23c6181825511e12a0e1b494990666087c9da4a81896a2d72533cef31f92064c849406780ce0ea45334a7f969e0ebc5464a7980fa020c17e4a738f224b3a538ca8f02da2d52537d06121021c448444a6794ce308a2f0c5e10bde17a42f18cf28bc3178459185dd162d17862f385e1161129ae0e28a6983963fba533c3a1189d29965328b7d07622aca532c3ad075e2a6a530ca61189e308c1cf8bb694c329845ca83ad180d29861d383a31719297e52b8c0d07622b0a52ecb9b153e0ebc5c348938746224a52cc3ab15cd295e1d3839f074a2b4a529c7850695153e2a7894a9457102465145eb8bd617842f78af29447554caaa817a8ce719cc6514a0185764b7436349e19a523f124e1c307042126ae0f189ab0b6618dc39349ab83ca287c27394e0932713a42738a1e92db0c0c7b1817112d9263e05b8f3892db0cbc422495f8eb214c41f1813c927f1bbc909475f8ebe4e5247ecfa703323aca3d2c3570efe1e9247ac0bf05c25c3a469c8d314cd23a6126824b0519208603a830704450fe623483f8850703bc141821baa8a563a004c0e52a5d001e11888210ff202e400380090435233651196849183057c295943c917f0f1c45cc24900e922de13383b3059122d63c787690f5d223e3c792b891131bac47a488781ea4cdc279444d889a0f82421c11d0052083a3f8c0b10166008c9f847a7876a4ac213dc6cd04f5196e3b585ab0caf1e343d845d586d6471a290c0ef09dd0d1e534834714ee295c3b48521150a52948ce878d13c2257c49887ad0afe16ac2d18a01143a1e1c20285ff23c2223c92387a68a4329dc534834714ae1e043758521143a17542d58a0109f215fc4c789310a8f180409492190a8d18be07682fc8bab29a453b834714ae148450e86eb0f021ed44c7835306d225b417f8931075e04a493a85468ab310142ff8f788a43168c3c892d2868f0d1c32b8521068d151e30091908a43263c29087650ec625b4a4d8a008a431b3c01b80390cb622fc44385470b56148450045478d9e00e401b865b1182210c3da8037006a0d4c1b48a2b12d9148601c80350afe168c29084f914390d1e5348a77138622244c785d5233a2a14b848a710cfe1b2431788b7116a23343c092031182210c47e88bd0dd61ee432283470f9a151c4b693cf143a17cc5174547880200dc01a876505fe1fc4190854706a628742d18558868f00dc01a834707460d044d593c112da1d9419048898baa5c24538919d150a1e04364862f116e23f437585db0f9a263c1d789308bab257c2ea8a710d9218bc45b88b52af2263a2eac5d512611e9e52988888bab13844af8a2f0f4e22e454287810bb64f9c4828a5d145e1eec22485d52a4a24fa45cd4a50c16278450e89310f0e294c99d47a792be28bc3dd864511722a14a5293c92c1a278449883b514e226ac36487a69173257c01b88e9143a168c9e7896d0eca263c45c8a7109c2538a474c95f145e17cc4748905248e29644c782192af2264c5388a5dada2)) (q (ReplayFast.packedGroup 6 0xf4694808d12ce16ac318878d0f7e36fc3d58d99089e590a6dfc78d2b821eba6d8c19d1f9536960d190949b3335f44b34d2992ce18c4694945d1afb16ac9614d29807a53cc0bb4aa981a2035c7534a8198522bbc54086e286170c2c0174a819502356a4b3c03d0f1a4bb4b6346a787561a9a371cd2921451496a0c876b1c0500f66e7803d0c1a18cc31886e312ce1f3c6cc87bf1afa14ac296852525fa11e461187350f7e1d64a1d8d87064e0c1c69b8aa9056259ea6ccc7bf0b5635f6227821e9ae700844f14967807a1b8c0af86310c6618346e789671ae61cd423c8d7b8a5636fa6b9d43b0772494c0af8d730b7a4bc421f93cd155135ce1dc925318634bf4554caf7142b42240c290aa92cf1efc3c685ab2c421ad410f47c9a4a630c2371c03d0c662fd20a4c13f0292405a01ec03d2b3d11ae37186e915510566613852b08f100f66e786110e0a1efc3e487cf007a36c40ac815f184e14ac2968ad71b32308ca43847882b300f46d882cb1b9e184422587050f7e1c3450a84411af616fc0ac8d7d12ce11ac4d1881f1ae6142c0874d7d807a198c3d94a158f9235f450a8c9b8f7e521ca9382b7193528566be803d0cc61f246e7861108961c143df870d142a12a456b8165076e0f3c5ae82812bad35f601e86631b360b2c3e48dcf0c22112c3868d7f1bae29bc6d381811b7100f63e487cf1b9e1efc01e8dc117ee38142d8876b1b4935cea33954526a2097c6be42d985b235ca702c7ff1bfd370629585b10ed61efc6118da59b861eba01ec5b11b9e184401e84d103ce2fd66d28bf4807b1f246e786111c0a00f25facbf520a100f68ce85af0ed61f3c22587050f66549c2548053007a3702702c76b0f921f3c701c3bf0f5d37e683681a51da537b60c381891de91f266e7861108961c143df92532d8e1d1c3c6938725fa37b40af8c270a562b5c3e484789bdb198c6da8af71bd937ceb2a865d0fa937c67cf819f1da137be36f82929bdb3f7c855817f211137ae81f90110e2240e26f4c7112275001e87690d9221240e47be80d30286001a6f3c349068a43fa6f2d02d201a0d0480b4ddf86d201d25cfcb9f150d376ea938d369bb306ec8364dd7876e0bf26e7cdcf258537567be9081037640e26e7c9730b5216b43198dcf27d63746a8989eb2cad373e1e794c327d6558469b8dcd95de372e2e88b209b9316ac4b94dc7856e47d26e1d54d064e07fa01ec0ed00792e7e6d38a6f034e2e7c6ac8711207d37066d38a6f030605fc7e54db59b6a41447fd81bd213936ee57b91569b733bac78487111e0536de3a396c69b6b36d483b81b11fdd36d60d593449b6301bc03585be9b5b36b47dd4daf8c66516a6d6cfdf0e223f626d4c1a91edd31ee63d8b049a6f34dc6d48f39035e3fba63dcc7b15dd36ae1a48a9c9b5306a40d38f2a950f2cac5438aee81cf039c01e4d599ab2418245ac8b52349369e8d6908c9b4b065c0ce81851f31366650a84a91b3207fa597c9531b0d272eb0b92bf02ea272c5974d45a12e3fd40de9048889f3514611409d889e02726d1c19b032e3ab26d0c1770f65308e35686bd08dd270e4e1833695eb27246118d7c9387270c1994aed945a0cda260c4c115da12d457a4d9f82be50fa20dc7052386106a025c04700953676037806b0b790ce6183833898c301f403c85bc88e7500c23948e782ca0dca3d9c8e70f6631847638f929b37020ca36414d829a24ca6ccca311b0d285650a8b7c959b02a405595a2959705348ea4a93959a19fc565431586660c545498ab29b2f0a0414486c69b2b1ab435f82929b27057c081944703fd3646ad180ae9b1f1ac49c74d8d8d565b0263ec68d0d0e31f26c5c43b0839362621f83fa9b0f057c98f4d85904a2bdc76d818f209d35fe36f84748977308425d8c1297e3404c87a834921910a2e145959490471ac44114bdd8e1a2f743468bf09afb00bc4e283e099e755dc3b78212862b0c546798fc7063242f218accf3062e0c547d74d31a7d259746984cf3a16e3f0418d90f88097012c6794d7b8ab60b2c8d84aed89822bb220dc41b26d92cc6253843b08a12cbe04984aa95f70594125837295ef35ec5988687165d2b5e21d92f4956f112c25449a38e7e268a549ca9321fa40941a290d495272a4c80a8341200d2a4e1a18349219509e657d8ad715ee2adc549868d04f12c967148b2498a7166c4f543b998a60ee26bdc68d2955207e3a1881e950f17245904a81950e0b445408b5a99b31acc66c4d798c964a726bbca7916ba16fa329d1ed25fa194a6b3c0471acd114638284ab094e114420d4929890a4402329c92b124a24bc4908653125130c6383826487730ee46188f2d038e3f826b8cd2d16161df46968939164935ae0d381b1036641d26b4c35907ae50326b3c049008a3c7a6b1c051048a0212666c6e9199935766ae905f038e3f8a6b0cf5320c206ec8084d5d838206ec8074d5ba11a3d4c0d790109ab342340d39010932f265c7b7909d035e40b26abc1490296442a66fc24119bd35567f581b120e5318e3868c6318cb31946964d53a32e1f5c3ea86ab0945348e06f8d2298a730c462981b503623c6a5c9c89317250d7e1a2835e9aa335448ab842922953546219842522a12ba6124824d0665130626084bb15d134de8288f4303763fea694cf7d035e40e2691c0d11ef931963438d2298c7) (q (ReplayFast.packedGroup 6 0xc3e091803d2ab60ed40bb815927d5096618781a7035a40f2127cc8919010566091803d24624d349818452824700f4025815f068e05642db9707068e012c0af81590b7a10fcb008c61024600f412c86530782093a12cc34702b21fbc96141598096056401e943b09820964424934d068e4bf439a88c884b3056401e804b2876048c26087350a561c349a6834715222a0412c44c182b2012c2958123068e00f40af954f098216a41e0824f1ba113060af8d1e849f59543ec4159849e012c295870d007a4d341a3812302be55740ac8a8125fa249c3ec84c1076a05dc4644159849e012c295870d007a4d341a38123184e0564260825984b24c0c6bb424f809614ac1a38123007a4d341e087d926f21aac98b81771a624224698818f1e11048e1a3803d0096057c12785b72e0e0d1c025815f049e580401e934d0fda50fc53785210b7a10fc3e18123279a1cd429447ed8a420d1c025815f049e33a2329d28328f51486961824f8fda012c42485210fda0d1c025803d269a093c39a943b0ca5232650a83dd15ed194e1ee8c308a4300f43f6824f0e1a194c2208520849f1fb439a804b0a560d1c01e934d02be1f0caa78d1f260616a412792fd2caa1f641da817714de14a646485291b75093e07580af282a00940119553023a0d94103824e93ab023452848c9919245743038f8291931c44442c19121c51fb6025852b068e00f49a6943b26061fb449392fd08f21f64aa792fb076a05dc9ed8d848fdb00f4025852d0a560d1c0af870d110a1104aa784ef00f64d344ea87ed119127560fa86652dd2210a464cd311429221601e804b02be14943f6d1b9276605da329c63d12e514966dc818f14dd0d1e1a3803d26161ad49e4878d00961efc1de821f0a5a1eba1a3c03d26161efc025878d0d6a0d1c631815f1a3e552c6e193d2868f012ca1d803d02be0d1c2928653287d1b8e1b483ce8ca74c2c35d86ab05264c34990852b0b56249c3714525809600f498586b50f1a1efc10f803d26160d1c025943b0e1a14ac2d5892709d62e7a1a3c03d2616012c35a878d0f7e087c2d5803d27921e34292404ba70e012a18ac1b703663caa13cd48704f1012e01e834700962fd213cd15f015d027659085cf1609012e025803d07824d34aad8d8b0fb21ae435593c92a9e02740b1857f0cc6186c4ea846f087e16f41e087d90d72488c355846f07c6115c9bc87d702ee0f0c3a58337269a4c0c8cf87772ab64f2416795271aa2194ca9c89eb045a092413c8dd5062909e646487ed04f23e045358f6e8ca7194c53e88851ba927560b18dd10b524b0a025c03d00960d1e63381768097012caa78cf8809727540b1809d01d6079c01e870d2462366c98586b927921e341df86ab08de4d343cd834708ae362c98195270095275604e803d0f1a4f241df80eb02c6079c9e992c28097012c2d985ab0c3636b43d78d5102922c8c3b489d507fa08b46b94db191924c6c9724da59b4a36c47d54da5832e36926d7c24b11f5369e626839717dd368664b85cf1951366e220863728d12c8e6a88f7d229640e48aa90ed01a6236a4eac8c9208624e606a80e11ea52216464893913a91fb646480d5164600d40258b23099222040a487ec800f22140034d71859603bc31e4cf99b5a062c5374c67876a4de23f7c1632a9e36fc2de409da76e1fbc01e809d2a9e51743ec83c115a91fbe9c3803d269a027498187ef08a635c4aad44538e0a553c59880e50186009c22993668fdf00f4633934d0e1a2a442608d8b0fdd319e6338cf91ae30ed465f4d299ff642a40e48f4299f3319c1e54cbf82ee2fd2633c09d2a9e2b525cdc5d1183d2b566d681a11b712a4622094648983371c98091f484b309642604a818c7a16a4a32494581b2036c8764825904a1f5a063c0c7212921f601583fa8fdf1fbc4648c66904b1f643a593f48fdf354481c8f031fb2452c8aa8b9b1ef911ce548839915a9044623e887c813b00f491893c9076a0274386930b0222368435c86ab0fde462c65f84728fdf18dca2e46e38e1a13ac54045299efa070c8aa43dd904a209c187cfef0366421a088d2c3013b00f498592310f1a1efc38685ab1b920444187830502ee1ae435d86ab08ee25141ee83ef00d20274516430f807a4c2c6e487bf0f1a1dac08886b5279214a41c3830e8a5300f49e49463077e1eca187c7bf061d044635a8529124d00f601e86e301fe502c3f786e302be34a40888ce98b7a58046df41118a5604440ac4c9b888211e2631c15f1b860f3a468c95302ed221681c90d9068a44223d5c8d121291b8e01e87bf110a1b8caf987350c1a521c64d8db68dc71b8c63186310c6600f4442808d29fa1eaa631c03d110a02340bb8ad782ea042c4b3c3b526b91eae6d381971b591b8e44287ab007a1c342db89a30fde4e04371844128d21c144b3964a8dc71b8c3e887ef27021eac2db89a31b360b2c01e870d0c2212a421d8ad71b5e05944b38dd7079d259e36f91bf02ed1b8e3d585b70fde4bf401e953f0afe494c6f983e3087e36bc4cb8af71ae233e485544c192ce130457b8c630dc5130667484c122ad36fe21f8478910b1eac44293b69b3333a485547ef8fde05dc01e4967a156318c85148858c66198a3f7c9730c660ed4306803d2a7e585c3f789971b991fbe9299311110a4c8403d870704ce1fba3d5c03d02ee) (ReplayFast.packedGroup 6 0x44aa71cc7471c7139563c5830324dd2cbe3e08b2e9ca31a0c1e74b2d8dfa0b8caf54add95ba3bd2533c5f1195d064e91c951282ff064c5968ed702fe3aca26cca6709b23b640ca8eb49c9303b41428c849c8f41b40c290949c8b152c89046b18d621ae438e49b783a226da721c7410e921eba68ad0691f8a061c7784c659a5a319468a4a819502439a1efd35f23c60f7a14dc29b1dd1388682281bf1fe1380e7018e2121353906716904703963f8271dc233047a431a554caa9019e3d0a6cac2f52dcd322e6ca8c8b051938e639f87550ea6257a713c08100f213ca6a2ce271a8938d6b318cd49aab35548259099037a3fda54fca9f15592ede71a8e2f037a3ca2316c62d20a11a565db825d0d2907be0f7944a870b51f41c2826d021e00ba719ce33210d38de96e871b0e32573a71ac1c11c5d38ce7ee81892251385e70b8abe9c0738847014e2f9ed641d40dd90289b031b5c6c0414b828a052c0a88f8894bf0eac52f4ad99c5e06ac56c4e2fa0ea06d479b4e219c4235ac7f681b91fcd38b60df81c51fe538ae8288f4303824272713ce270356069c8124e27a0e206c47f44e218356069c8144d55a72e355270ed139036240f270bca99072a2b921f7c9111e2907ae0f585e10c26130471086131c2e25cc1f781d12c46567c70e80ff1c52024c2dd8e269c5327149b7802e9c3b074429989550afa14d41f883f706ca0d9c50689c5042227ac0468dee87df25cc71086131c2e588cacf83ef276e03fc4e494371c522fbc70e4e298dbe48eca1843ef9092023471096232b3e25cc70b86130a660fbc01781050f82521c713c31516553896130935a9c473dac81481af213538862f081770c26130270ed09303363bca70dc0f906f92536346894c96d72dac1cc8c4c989f0f546964add83364252033c067189e2b741d78c0697df2dac1cd8bee9c332fbc5b583951899385e3098dd6868f0a141a34d9781ea365a709c0ef1c2658126cbc5fd1b2e384e9a894509c0741340de8ff898131d242984b93833a3022310c6211c052c4e1cb8c3c910f221c2754b0181de50e252cca5f14ae35c452c462b8c56189c31490968c431874310909894bb2e4c52e41db9602076c5894cdf82a2337a707c2670766495a1f0c43d08720f82315d12f0c564262615c69d185526664cc8d4e9c1b38b457283b117311e8e3ae87a29c135c345cc4b6396c62cfa703c19b2121380e84d862922690db62eb8c7686d70db41b545d58baa4c923f3ce030fcd137e27284df010937a612f802e951b454c853862721451f9e54687e72149375e6eb8de89c071874310861f213d37ce22492f32e2537a6854862922b1375e30e8621214d0f561ea8c4c960f3d040e38ff895432d045738ad30d3a2c1a54fcaa1153a1a7454f4dd18d621ae43914b6396c62b921bcc5cb06f1373e83a8fcd030e3bda697d53d0162581404884aa99af02a457a4927a8a21c8a1eac3d51a5d0a6e66b892705360a7c7514927924e3a9266bccd7030e37266e4829b053e3cba6e4cf35053a415a66bccd71f6a0a747894dc39e320a747db4a15a49e28526b2c13d08be11646b240c581d203126e0c6f92bd536fe81a903f0cd640326ddcf2b053a40321bccd1d06f234826dbc15f087e14ac2e04d9b88821c9264dc43f193510be09e842f084639f255bc7790ec256ac1ab939a87ab02b4610437b809a014c25342f787aa0dec12a8a8a85db1bec55b42e785ce0bb404242f185e20bdc0424d858dae1c8a6c0d45d0e410dae1b580849497382c52540e7809a039a15cc2b923e935de1a18fc29aeb35d4851862122a935d630f862b215135ce0e18f3e9ae3224c1d68a5c9abb45e414d829f1e9d34a60e581cd1e5533e67e78ef9030e41da675cceb19f206f40e08f2a99f33ce40e38fee99d73dbc81681bb20ed2c8e6ae8b2288170f4c211840a99d3112c96c4cb3992637740db8d74992706a40d68d8099132374005880c862b0c546944c819bc607147354315862a4cd263ec1052815199e1dc849b092e54ea2f5c667196617ac57f4c639e463cf2229d37f08a5209e0b4882684430e8c1104c618f765a6a449c39f112523c61d088f0890717dc24147e38bf21f8a62ec13f28fd194e0758652986304fc6754c2782b6347a1fcc43d07f10a463a482908c4b011c3124bcb828a482a2b4c0290ad10e0e02483828d531bd4354401981b600625cfce011bc606b474c4b239ea23c840de8f309523422c80681af1e9d0ea61d883a914b92a066f4913294d7479c5954a51996617ac64949a7934e2ea23fec0f309e50b5e23c8972817b034c05e87fd05ad285625385570d7a1ad425548238dbe208c23b49a7976a171c5d84927853a3b92464d15528b243c23f7cfcf031641da3f6cfdd03423c1a29cc053005e27141eb85388b6f269c2db8c5d073e30d22dbc9a71795093e63e824e8a5347e48fe86928a4355848ca953c85c30b8477d84591e010b8622e845f22850b1635586b305890b7617082dd010913062608191033a4132260d093030a41aa229d44504560c1c03a417b81fe53d4182817a868f09240ac430fabce4eda13cca9f11262a7212cd48b0e2d08561cc8a9882b3270c10a4123a30e4d441c7404b84b241447fd81bf215100f60ac804b007a048c981830f23f61d1c3829231269a1efca938d711662110461384cd04f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x520440294709c5737941a18ed89c030eac1d28c069a971aec35989cf0e3a10f4b5f4ccf938a14d235fcde3030a380201fcccf1a961d5435f803f072238acb2586b50d5a579c3908e3a9c57352c7158e3b8c8e19243768e9a9c571ad46ca4c759c7631d20dac39b157d06ae71581b503563ce26a5cad7199e00fc3e094871de63b0a56bc03f199e3b9cad9808d15ae00fc3e08ccf1dce487caba80eb1d963c0478895b30dbe3bb4b2c959f007e333cad98d1f02c63c844f7957524f6075c0b4922126ba4c8c78b83c1169a1c0478e8c2f1a9a2f1c59d8cb71a9645ca790cccf2b6600fc68f81631df649ec696959f24424d74b5b83c11a563c760d18dac9e2f068c7ef4f1189325142780c03f199e3b9c0758ecb2aea1f043b995d50c293bb691b86149dcf333c6f0c8491b4935066b68dff03023782667cec7199e00fc6a0815b25ee056c08e830d1dce0e42774cf8314de06ec6f54ee7a8ea25ca757c0f105f920de6c6828d1b1e20dc1094e53876a5002247c6fb0d8e123c3914d41999e4faa40cc8191a81379e07991b0999f3b5456ecb9315b918b6316908295c705bc5714b67a1ae379c8164a719266394a4f7d1270c4e448a0fac74303ea07c2411ce0d17e51ff65b78abc8cb306946dc449989321ff2268cf61203206ec83442bb80f601fc7a5403f807e0aec1e18cbf049a3b9a254cf0115c50aee6d7803f057611d60788cbc85770f2401f817707822fd401f83c102ee4fac02a803f078205dc15d953d1dd10aee01f83c105be549c776427387822fd201fc273007e0aec0bb93750f6509ce01f815d26e60aec66740798df21bec30a403f857600fc03c81771d5d01e62548475007e0aec1e780f300f201ec421868921c605dc8958273224641b43888b6714e112a615d847512e613946c044759e220aec763403f92e60aec01f86df079e363c0798474807f12a415d803e84bf1cec32c403f8dbe0f3c149937d1a66079c131825f007e01acacf89c50a6d12a625482bb1e2201ec03c89ef25e2047426880290a160404308899f0a5e1dbc41144a99b5e184c30a82bb0951134636f84d125d53c4615d8cbd199f05dc9f544a9879e36341468d8f26fa334c0ad81e725ee047407284a9005215ac1098ccf0dba1b0c1494f0182de2c7a77ec9a32b3d3bee07596d89de7309c02a8ee885b30b6477242bb82ee0aec6138ec29b5f05dc76142bb82ee2fd41e583cf264a05740118eed01c6549c15d8daf06e53bb602a81771dd334dc7724ccf820200a4667828d2bfa33ca773c15d06e52b0e6c68d8f09510e9e54f8aa1075a0e9c56148238426208a772cb2b1dc3172c5904edf8a0e54ec76ec0130aed0d8e11a8362965f14b45974335866a567a684c1491a113b6e01a80391fa13b661a490cc9cdf39bc0c881a31f2d3b5e847819d21f53b5693d8ec79d8e3b460d281a31d713b0e761819103463e82765c26126a13b1e77a81a11f953b0e836818b1f952fc6234957088cb11945f89019068a433a75bc39722c53ad62838e8b272615d229bc3f70ede14da282c5051a55065e0cb908c9d63357487390c705423d4a757c6891a5d3ab6359918e9d5716649614e99a522567a747c427085a45026f8cdf10312063475b446597e20d0c1a0900282434bc409080792af50f6623283d89b0f15746c34c4f9d164dc2245c48b1799086e077821a86f30de4627429f9f123ecc1a48fbe808b011414f931c96272c4c5f0410f8a1e0c34087452188f2595429096649d171cec3a08576959b11e44e48acc9d0b03847384bcb808e2f2a741cc170b9e307a740d04703163e9a2abc5610aad39ee23f8da0892f03a424b84f29cf3169c2d2808496a30e5c1cd8b509cef2ea45c8869d1731236646c8ce297731a1c3468bb89ce7141cb8e96a09ce310c402d44f3887213ca1c1c0d3070539be831818b1f7939a68928545203d3996a828d489cc73f0c83381871ddd34be697906c9cc3056c98f403f8dbe00fa698c15b2a9934be6f68fca998b10e4aed44bb897630ba3d2c5870f4912e625c8c3e984b10042028c2496c3362c5b0448b89162e62630c29d01791a26630868917b131861cd839716ad30663b493368a8315042a5901c98070fd46624be7a08e063c76b40b1816248940594b8f93fa18e25bdc6fb2a7a4b04697477d8f061df25b2c78b0a7d2d8692a841e969b4bf437643238ece0e6c1914a1f8b56190427184dd143d25ee27086d708e923de601839b16f520fe27e883f254122965f0839b16c1228e5f3839b16c91c0e38182c890f30bcc5c74873a76e53d49f5483f920206444504301872e0c02191c64303fa0c8a3bec7790f0a3062180c77d06011fe6682883f198d1c3e77c81a11f9d1bb669896608d130e5c1cc8b4c88231c0420896948cb31d2429b454d93d61b8a25cc65919c9122e5c880ad1791121e4e792a286b7470420e425b807a18ea05cc4050dda1e1c32284fd0be2112443988a5114621e4923888d0916121c1ad88f70a9a154c38784b90d1257dc4bd8c610ff2096c05c4ac5a23e44742a1901a8fe713e417f87670fe521ce2f88ac4860313f40b785f106022b12189c8b10ec21b24346831310e528368e88a0d12a5397e8dc88fc9cb71d2c3d84e598a124dba72bc0d52bc650a21c0d1272042150c894430186021d843de8380958b05bc5624c6598ca) (ReplayFast.packedGroup 6 0x2a6225ac4b516751d4e46c8d488c97192c3a947f19a3617d468147b782da05ac62541df8e6e077a3aacf551e9a0d1479247539a0e17d4690474d962a17cc590474799321804579473f98b60e645bb46bd8b76265a0b3c11b02cd1ad61d78b8a8d5b2b1c1d68aa28c9b00343e08953263d0fbe1f78ebc8c9717ec45346498126520a1d4c7c30751191e35993ca8c4b34dc6e38db48be338840d681b31fc90f6670183d91c8235ac7f3459795822d041ab8ad28b03304c5f08357197115c60dc8e40838315c40e081c50372073479641c18ae22b6482681c11e8115c62b885811ae6411a2c0c1ad036e3cd22b8cad9213512d657e84b515dd15363a18e5a83570e740d54521899a14821add16106b512b60b48bb6893326ac4c9424f8106093a0a6c45d029911deb758940885f18d424c43e786a634221ecc1ad1c590d7e04f8aa8861f0c0c5d040a38286028a16cc5e90b0109fe04883d883df09fc0f7420b80fe082a15ec5430c49093e03688cc843b17c445941df8f0e47920a6c0db1311050606a8990827b0e844a74131861e2fd2051c23306bd0036098813d001a058c05192f6827b325444141318e9a38e4acf80a38146003409e83e3184618dc27087548147003409e86b50d5a27b431b871d0f6e0532006c649043a0144029800d1cda29b2006c21d00a20b6409e83e30262028c77681410c92191c51d824f0b2e20cc22b8511009e0034029819d03be29c2127c5d70c95050610e80a31dda1444027800d00a6014409e83e31b7a39f40a0824f08ae165c4198932849f0874034801b015e093a051c21d00d601bc09882d91346170405187f10c5227ca10ecdff027a0f8c10e8597057a15c43ff42bd82623bf2127c19d0336357a10ec97302630b6409e83e30e8e1d4c10e805100a60af41278631237a367428889a307ce115c2cb8dff106604c4a88854c87cf087415e824f0c620f9c09e864b08be35b415e821d049e1ab435a806900a61af40268631095e01bc277864d0e3d0f9e35a80530d7a013425787530e8e46f40278dbd1b0639f49448e94849f014c027861b027a1d343238c791c72093c27084ad08ee2f3c21783e714b510be00e801b05b2191c4fc89ff0d0227da127c74d1c720b640298051009e04f41f187470d6a093c4af8597106610bc40c890d0a325094469442f885e003409e80391d1a36f439f8e7c857b087409e83e318460af432595131ac9192e16c86470c9227044de8681137112b6029804f05b21d3471c8c7908ee2f3c0288649138226f451c858328490af6026805316fa04f41f18c231d0e360c22c8d251365093e3a68e391245087635a88cb095a18c422086ad110613a426b871f043a093c2cc85ad19ce358c35a87470fa60af409e83e30c8e192474b8e0b1c623274688424f895a5c5c441414d849e3a6a098c131027a39fc0a68e4c895b232c324864b095a4d7c2cc8a4a895b04f41f18c230d6a1ab42568dfd1bea116438e824f85b21924323824f18fe158c64344ad826204f452585110f6e186c35a86ad0e3a04f41f18e1118460b6432386491d363a2412784ac9107220c74d44ad85b204f4323864908b2285c63f8c871102158c43284ad1cf9292e09e83e31de528e616c86470c9231aa50bc4590995220e16c86470c921bb23aac74d1c7204f43aa888291971d3471c86bd0c8e1ab432588cb13da59c42b88e0493db1d3471c92c29377135c30c48cb8c821d3471c97171195248e027805305b231e423b8bcf0c8e248c4af464d80a2191c32693bb0a99248e486892314a9257e63c82d900a6013c32386491436293c5318563179d232e6a3813d07c628e4441ce9b10330b64323864918da0b64323864919191ede22c8e888eab1464748473f8a3226ea0a9c06b02a5153609e83e30c8e19247188a4a89830da470c4477827a191c4da89ed07ce285a227cccb192e337466388cb16090b6622792db05b2058c97b854c85b32b7423b92db1c0a15c416c88771b3d0b66702875505b21b8c4778dde85b311dc22786b528ee0b64260930b0bc10b6623b854d089e0154308849b05b11536227813d07c6308c4b944779dfa113e09e83e30d7a1ab422792db0b5611dc961444f827a0f8c35e92db0b5616d439f811f0046113c07586371b21113e96d85ab0b6a1cfc3db8d9f1dda506c2d98819089e03bc2a68b749033546cab083dd01391cfe96d888310321edc2d987470e7e18f407792bf0d061eba441d2db0b5604f41f186371de520663db8b190f6e16ac2d1813d07c61ad4356930b057a4b0c241949d1b411fc64418df68f6f257c3db88191a811ede6c2813d07c61edc96d85ab0c62506c6cf8c230fe11ede09e83e30ea61edc96d86311de7308c96147f1acd61fc26c2c17712be381240cc74d103236142d58e389b0b1d1c39f8d9f177f59b43d8495f8c661cfc3a3813d07c618d461187530eaa1d344af92c289eb01bc03484f4811f2b7404786f90f7e361407684950dae2efa6c2cef3011e1be46c289729de7023c3df86f915ba03bc8b784949ddb0074035811e811f3b9c56e803f0d7e0de4182966b07221aec0478e1329fa3ab2773cde115b93b8e0bb943723a128f61cc8ae4947734b451d8681147938eeb988e071de102569089485012a5ae219cd4450672088a02bc0571dc504ae841903b226e442c09590ee900b)) (q (ReplayFast.packedGroup 6 0x12ee9cc8449114220ba25bc3c104e60ed45688c1f184205c42f184b70f9e05dc9e244b7877a0f043c484890fca0be417d878d10422d9460f84bb1841122613983bd076e0f04167839d185e12243c68b9115a2095c60f8171096e096c9e98c132cde305a25bc2570f1a308425b92f9007a1ec43b584bb8b8e305a25bcc1309764e643ee938a891330bc13983b707820b3c1ce848904b62e445688c1304ae4e64417920922da307c0b885f9089212da12dd2f90c1a096a244cc2104e60ef41db83c1059e0e74416869b0d2e1a6446392f917222b4460984bb0bda02dc9cc87dd0911231e617803d07822b4461988c7183520b661782cf105a4be401e8ad11866306c2c390a7183e05c48418ae30b763dfc0d792e2918f161c0ec90a6905b30bc5c88ad1182612ec12b86e9273220b438b4273876a09cc60547e5811e48aa00bc78d002d1aa626b860d0c7909ce3f28273077a0ed462b86a925f220c2354c273076a0e741e083b70fca231c5ae8c5716ae1b345cc82530d5231345728a7923ea0cc4ad78c3c8d532e6416794a523ea30f4354863b123f168c01e46a995ca02dc3058c4b0272310c35481291add231e3f282730f120ef41da82ef05e6231c48dce790f69231e62b8831807a1ed23f2c2730f1a1e241de82fb05f2208400b87e49043278c3da47e585ea1e24139865f25960ed41e083b7077a208462a91a30f1a2d9417c82fb0f6a39e49c38831118e2dfc5eb8bd516962f4c10c86ef04a60b643f28b40918f2d5c5cc8c51188608640fe81291ff920c65478adf156a385c48d48218f1a2d94b0682f905f61ed45098e79006300c493f47ff8e5e34da3bbc6251b322b6c54892970cd60d1420c9034802b182c00a4677848a2082139c3b515ca0ed4139879318aa1e543e78777077a0edc1e0839d0cee0bd417d8b5718b62e64621825304321bbc0948b411062211c9fb8bd908ee1fc233bc3b504e61e4c62a91a3076e0f041ce8677059e316c5cc8c570ffe1a1c05a88c68cef09cc3ca84a187821cbc33b427389421cbc1da817704e519de2dd8bf489430f041da83b7123e31549a686ff09422b940bb8d36894347d42508676923f0edc1da8b99076a2b9410c866923460edc1e087ff121e47d48fd84a1211636fc0d3905a8f130edc1da83c1009e013402891ed0f1231544a4891f0ffe25da3c4c3bd076e0f041ce8995060647b4028804d14da24dc4b1878904321bbc12b8b41106220bc423916d06a249b452181bb1e752d969639331139d2d566258b69072a2fb25a0c3c9079e0e749534b3d809e4b32597c7910c2504ee084813a963f0eac6064ab18f7a2ac2365c6cb2d0d2c76a07864096330ebc8ed88e486db0db46394b11876a2c6ca604a058f221dac28387588f0f095c3c3821914092086a22882094af0f0c4cb474794ae1d1c59e4b03834a06747504af382b6055462749f3876a274a35bd313099a112c3ed84ab2742470435b86bb13e659522b1caf30ac62f043468bc295e72ef45dc8bba88cf1beca6541b783a21e441b487ae835b098c6f441a983523ea478781c31f2506a60d68f1503523e720d6c1b7035a3c32230c46708c21b1a005c0d508fe002a578d3272bf24c3a573c2472c8d2b8e1e4890f079d2a0e064841b8186009c04b841a94bf511403a47f19506012a3a3c7470fe1295e3a38a57162129762fa85ff194d295e30085f316391d1e2fd860119dd1c7689c909d036640b22b8ca5d14ae297c57343d99c0615c41ec448399461d1c65184830be617ec578469d983e347434e8c4a8c7f135c31f46b5842e4aa468b46ad8d5a0ec435a43a787520e9a24cc49909d2139c38e8e5095c32eac5c88b9916aa2e0a286d2790872571c947850c95b31dfc9fb4ad78f2227ec4a941b19d9a06c475d463f8c1a18fa569c16d15c12b1e0b68ae2958b13e45b24541958a15047344825876a2092554cae5167e2c1434e8ad0817302e458a4aa396422cec5578ae516722cfc0b794b315a12a0e9998314914f229c6498dfa8e8f120c3a342c1a5f60b044dc4a718bf617de2fb8afc82df05b40b78ae4801b003456b421b801a086a52dc00d2d3d023e006808e891f00342474557801a155a52ac00d165d293e0068d30949700346c34a3b801a398251cc00d263d28360068a0c942f003471b4a01801a365a4ffc00d1c2527e600696cc924f003449349f7801a527a468c00d11a127ce0068d6893db00346a9428b801a0a2a4e0c00d1b2526f60068b9c9373003450049a3801a2a0a141c00d0505055e00681568947003425145fd801a17f24bac00d12e9031600680c4933f00344cf4291801a0a420ffc00d03fd087e006821e892b003424a448d801a12324c9c00d25191a3e006868e840300341004991801a47da2b4c00d0ad1262600693dc92bf0034b0e42bf801a0afa4a9c00d12a5253e00695448923003424842af801a0aba4a0c00d2a990cb6006832c864b00341924923801a4fca084c00d02112436006948691bf0034a4448d9801a5032469c00d28a1233600691a88207003408148cb801a472204cc00d01311b1e00686c68eb300343ac48b38bf6421a453ccb31b89220e23b816690670d941b38a4090332c7c46f8b028fff0864548477b87561dea38ec3bd0f69140e35986bb0e3912d65908b39167612d458a8afd167e112428141b5836a) (ReplayFast.packedGroup 6 0x375c180421585de0bcc17a8167005a4d3412d80e709121e241de83b507820b3c948836d24521b8410a876f06020a8c2cf8c5286032ca455c8b251a59085628387950f7e35e4347841923a602045d1872f1dbd059e016934d04b6039c2448273076e1efc0b3879512460c2410a82f305de0ac417bc1331dbd0ac60e8859f023639ca10ac2cf0429059e158802d269a468c12d80e709121e241de83b7076a0f041ce847702ce0c0431d4167a3ea0bdc17981f702ce0cbc19884eb09e610f4a158af519ae27240bb95a886631f9c595432fa69a00f4a018d8b1b622be20b3d34d13d60cc420e81671b6200f457c42f796ba29e419882f727720c0601e8b3a85ef4d342df86990fce2ca45528a951cea2c9a158c02d269a039c2448273076e0b3c17a8215842a0b2a016c789077a0f043e7830116ca00b4305808e805b00b4180878904b6184417c83bd07821a5c4418a410c8100b618087cf0f120ef417a87d104b6039c2448273076e0ed41e082cf1c2e0bdc1658b65065e1efcb3d82b103e600b401286c70c221a5c399845485ef0c0407387cf0f120ef45b2825b0dae0bdc3058a8685ef09cc0738489076e0e741da83bd09420bd436a82f7155a2a2c54d96e1154d0bde1818e1705ee2154423885723ba0b3c12b885106a2085c15286f506950d46b3d835106061ef45878b37152e2aec3c583570ec252841ca90131c7e43dc42a854924dd0d46b3d82cf1b16385c42896b7166d0c063e7825b01ce0ef41db83b507820c041a88b3b0bb600f49d68401096a184225bcf4f068a3caa25ac03d0c82137421c95dd0969100601e86110c8203d46b1967b15450d46073860b1dc90c063e783bd258e0c04197859f03a2046c9b8432f8c1600fa180c3b70f9e0ef496387d104b6039c1da83c1167600f4441803f007a2d743208a330dbe32fc3df811713f24fac140821a85972abc4288b3884b71e241e0825b05961a5c31f42cb84b6039cb688a8684b7039c59d83c104b606be77280e7891209cc3c483bd076e0f041ce81af0f1a005c32d92910ed64b1c9988b650272195c07389eb007a0b2c91885db06062dcc6808bc71a3223c43c5812909fa1ca2165c2cf0c22209c631839916be2d1412b96791185005e0d7827309120c0c1de83c1059e0e74165801704ae4f8c42b885523ba4e64446959f294a325c180857f0b46148c6504301a94a1e343d8875b05b252b4650401784e60b2c0b8839d07820ed41db83bd0f1212240d7801717522ed4a528ba52cd222a492488f1168e0bcc17789e327720b6457042cb873a0f041da83b7077a1e241398489035e005c1658bad05b21ed401e85b50b66273c5d742d98b4600c2165c27304ae0e741da83b7077a1e2424481af002e0c0c1678d0d294a0c0465440318c1618ea00bc01700620b2c3c687bd1a32332c1978cf1007a1e2ca1682d927721ec44458bed0ed22674689432f8f1a0b3c97c8ca91a6a1ebc3da81d10b4a169c4f58b548597186c4d340318c360b3c4d3830304ae4f8c42b91dd27320c0c9f188550bc61e342e38c9725f2331c3c58129285a153a00bc61b06060b3c00b89a704ae4f8c42b91dd273249fc2e396d1192d005e30d89a705ea0bec17c801716aa197cb06861b0f7a0b3c428850110aa0b2c97c803117d233246768ac51a210b2e48d861085474be43ca87d10dfe1be425b87e6835f0edc16592f9091209cc1de83b507820b3c1ce832f02e206bc5e482a3056219dca398b8306ae419a151c39d07820ed41db83bd04e6122416581af17920b3c97c832f174a17e48fa82a3178a0d443e886f9062a47a45e3945723d50d461db839d07820ed41de827309120b2c0d782cf25f20cbc0b88bc91cee0db41518bc5176a141c3ca922908020d4407a808f1c4e13cc5e385790d0e4a1c8444401978a2f2473b91f50b36157c3bb4351878205dc31641af859e4be4197830304ae4f8c42b885523ba211c9cc834b035e086465a82a38dfe4e9a0d7c303059e0cbc9f18855108e095c42b91dd27320d2c65c877f02e20d4415181af02ee41021a5ccb90efe085c33b858106950db630594be865f0c0c5d88ca904ae0c069cc8625105d0b2e139848906060edc180870505962ec46788d1d2e5a1a6c3c5816b118621544238985065e345c200934d294e176c2a88d0c865f0c0c7b18985042e345c3c9867c85970c04382827309120c0c1db83c10f7e0b3c1ce81710d520cbc5d58cf71a0a4f8c42b91dd0b920db4267803d0596340417a86d72d4e161e4a791a6899f1c141ce8dd7151a1f3c24984cf1a021ba4a5991ef272233fa197c17106061e2c09485f509fa0cbc40988451116073c1a685230b0e18a4696458789fa17d43ce858712962ed2354c489076e0f0430686a904b6529c31d8bc71a0234fc8d19387025217d480547e5865e222a34dc48904e60c0c1ce888b0c4b45b40b5926c86030ed40bb83c1076e122413982cf073a05ac3f286250d362ec45d28bab06022e0a34dc30304ae1a6c936462588ee18923f2cd1d19722f243f1819d11e51f763978bf48d37215c42a91dd108e4e646508cb917c204a456c46999a9234b401e87e68d2f16b42d489ce8977042493e44b79c4e1432244c48905f609cc1db83c1059e0e7425b861b088a2e445688c1f1836095c0b885f509fa12ec60995ad09ae18fca538a831661))) (q (q (ReplayFast.packedGroup 6 0x3d7c0288f4f009e3cac1e183bf00163dbc1618d5d128d02860a980a11e32013c79580a300a212dc61881431e9e08cc1ae40a1832e054c028804f096e3d3c1198f2b00a63dec00d80031d4e00cc77681fb057a338406c800b07823d9c0c680a11e72100449d42bd8066054c028804f096e3d3c1198f2b0286000c1af87ea83f7108c2138f770a563dfa0a9c1530579028e05181fb057b3c6418b8f6683f7028c0a9c31102a5028e0278f2b00a63dec2a58f810a8a3dfc29e8051096e3d3c119814300d601bc001890b03f63df421282bd109a200c051879b1b3a16fc288863318ba3d0c78c8d230a561fa44318394857b014c7bd8f7d084a014402784b712163cac2a58f810a8a3dfc7a782330286000c47692351e8618cc4c384bd098e130c4be898d05da25e20fdc051009e12dc79580531ef6152c7c085451efe14f47a7806b00de18c42dc8bfb130e14443cd80a3109620044318c5d1e3214ac7bb842307a6175c1f4419790923d9c0c88f38820b24349f540fd893655641db86148017438c267908d00160ff47dd8c27034a3baa039c08b08c6125c4af8072818b126c06240c1851a36346c786948017002c80884a1031641840cb800b2022021e08293688017002c2a8400f810608b420b83d11981002e22280c1010e03f47a981fb001e43a400590ed0c365434a21852721de18e44248eeb08ba050487591d70ad61602043c00b21da03f449c8f5303f6003c87480470c3611ec0438fbb288643bc42492bf028a10c4775803308ba050482190eb045a10dc17840fda9d6024c4898fbb1c7a03f20fdc00f21d2002c71e85112a1a3eec28d90ef0c6610fc0fd890d29d656ec3849597089611c43ed41fb8a2254347dd851b21de18cc878800b21da3d4c49c8c2d21d6003c87485112a1a3eec28d90ef087e18cc00583d703f614f4acc956483f71444a868fbb0a3643bc31990f11ea6072400590ed0902186c46e881110ba173c30240fd921a15ca007c00f01833eec043c1a108aa3baa007c00b21da003c1f180470c36056ca8680ff24f614440e880c121e218cca3590ef268e21240bb96170a12051491f8eeb1ea624e40a090eb010e11ec20f94c50c31021e21580390992410c440887f045a21943fa83ed010e193c0fd826f042242ca060d50d0a22002c876800f0856186c48c8f531272072424087f6801f115c22d82bc8017186c31a863721e243bc0a28543001643a428c842d01fa33ec7dd906101820df4007951d08ae117c15ed5751dd5002e0058fbb031641842448572801712141eb863721de18d4878861b057a2464ac490610016153c67d42bd9ea6111424280f302b633f4116863721de18d4878950d0a2212247758033019e0af42a7c43521e512262349574890b18d4878863721de150c0a2861b21d6109c07e8fbb01821224a8689190a223d4c1be8591090a003c70f8894891318d4878861b0c6e43bc875842701fa3eec06081250aea150c83085c3161103060e481bf1ea64184a7595bb0182244a07ec5431c7a163c0e481a10911002e28890ef0a3243a4a8d800b0c7618e42ba950d17e2153c830400baa36404407e90ef0a7a18242af90ed0c8210c42b3950d21d6418407d8041101a002c7a987350a9f063c77540fd8a9e03f4846950d20c204940df8d6121e2182459a96b88acf18d487684310ada404429e861b0b1e159c7dd458f8a36386a2b3c63521da10c42b690110ace15ac29e861b1c7a056c2c09061093e1444669856b03a20cb22c0c8d124f5157e31a8551899e42322a7c72f202113ce24991d68913122477544cf833a438a07ec1d71c7a03f46ac8d5b121a24646d140fd81fa075c99583ce896b146c02d40fd83ae03f40828f9489431cbc7dd4489921a3d4a235d25f1a250c6607c944f0632494222ac84907fa3eea222c88520c110060ba817702164d721fec1a321c50e567bb8f7d08562e321b6c36d1eb6441c23f910286db0db47ab847d1eb10db6240892886a321bc794434b94a217aa198c151172d0cbe4828903117622c4389858f0f410c0610b82192422350a178c1e503c60212073c5a30f223d143a08c5f0f6a039c39284e709d21a0a073c5a30f6a09343c88f450e82317c1b88a4101cd0b2e2fd81ce854700ec961425b9416173451b4255809e34da10ac78d005a19c20d7cba7182a0eac57f4167944e275c49589570fc6315201dc03b13565bfc27086b112f61b5c237806f0042059cafa83fd0b56039a0b3c06b00da01bc724403badfe1384358897b0dae11bc32085b50b5616cc0b3806d00423e8c724803a82cf5bfc27086410b6a16cc17886b112f61b5c23785ab01da278c12495f507fa009ca7e40e7a9b21ed2018c51b0b2100b61e0878901ce00b40b382f305de06bc10a8e79006229aa10ac0e702ce0bd459d83bd106206be1da80e7005a2aa20b3c3b501ce00b4554816701ce1e241de81af0f6a16d401e85b3139e2cea0b3c02d01ce059c2228a6a82cf4be4073848904e60edc167839d035e182c9a687bd16762a645578afd16422ce412a86cd0892233a016c0e7091209cc1db83b5059e00b49a68167042a385c165421582ce00b49a683b704b647d407384890f120ef41e082cf05ea0bcc10a834b05460cbc32b8331110e375c594846b06010d2e31d85ad0b5227aa151c73b0fa61b843b7876b065e) (ReplayFast.packedGroup 6 0x5c66b436b802e0daa0f5c01703d5117e00b84de85cf005c17342dd802e0b72204c01715d9100e00b84d286ff005c4d5437b802e27c21aec01713350c7600b957c83bb005c0ee430b802e1c9a163c0170cbd099600b8a4c84b7005c28a4201802e080212ac017149105f600b8a4082e7005c5184167802e54e2056c0171411028600b8a02810b005c4fd406f802e27d2036c01713d501ae00b89e680d3005c4f14059802e2772029c01711a9014600b89ce809f005c4e4404d802e2712021c017238d00be00b802e8043005c042401f802e1a0a00ececb28e9006e30a8574802f24dc95f806b00d2005c0f38254802f0c2c00e801b002e3bb4050401780da008428880170c6a18cc0298051003a006c026804f02ea007c30c887719d635441df83c114fa31d4b5b819120b63fbc844908320ce0d1402c401f803600740ba806d0042005c034806b194a27345078e5300d2005c0358ca50c6a075c02189a10fc625441db919d003e0e844c1406d8042005c31a801d00360134027853d02ea1864036806f015a29bc0168cea815b005c021817d13b502860ba8ec280db14f401080170c32006c00e8175009a013c1da8cea804328d400b86090c1a28840eb804302da29d454486e50159005e03480530036013c00b857500da0284578802102cd02860358069009a013c0f382c6804300840368053009e005c2ba80690036028457881670bea28d20b3c9b50ba2283a050c06d00a6013c00b85750086117c05086010bd2291a050ca110bde2892036c053009e005c2ba806d014217d42ff89d0814327342fc8a0e80df05b40b589a480db006c00e81750141008627a801782e6010c035806900a6007400d804d009e05d41ee81d703ce18dc578806d23da4c0c4128167135e09940b580210b3253244bf8eed002e0efc5378e6f066e1422036c053003605cc034806b009e013400e817507ba079c578863700da01bc20489e90bf228da037ceed009a006c00e817500a601bc83d907f1cf63cda036c053003605cc034806b009e013400e817507ba079c5788637092e28ac036908700df014c026816d03163f4c4e8406d80de01ac034806d02e6013c02683dd03ce18dc12d8c850b561444021805300a2007408e852b2cd659544d7867b02d61324842425b88f214ac575417380d601a4029801d00360134057831d02e6079c31b84a702ea0d7412d849714562bac29582e084b7006c00e8175009a014c2538eed15d6102412d435d803600740ba804d00a605cc035806903ce18dc25381d723da4c0c41281671d560996021803d04c90c76027804d062a01ac0348053009a079c31b84a71b6226ca163d2bf07b9099650d895d06f6276a128c1c71fd9064e0ff833682e701340278314815b45d44ca40a58df21b1a021c0ad014a26540268e0f12c609843b98a89075a1e14712819313ca544c17a826f122e1c34035806900a2010c0278937016e180c4728905248e131c53684bb127e4abc47f8f1f080608fc09391672dfe079c79d40a5809a02b4707896300a2013c05291ed29a20ed425d89950f2a288458f8936814b2a2402680ad1c1e014c02896f9132a24dc4a180690036469c4b18051009a013c53684bb11f2279491c89c7014a3a8c75f81bb257e3b22056c0ad003a006c4d7896304a2250c17a8173126e05ac13283bb04fb1be46ca426580a20134027835c84a302b44b1801b135e0e6412b801d009a05cc49b816b06fe215c4158251138e48e44f280b71e650946034801b04de469c028804d014a09f474f829d1d9102b62678943135e0994544805304a202b440d8995126e291453687850bde45fa128c0ad05d6013402886fd058e1acc952825109420e7418e89e484b31b9412c45278d9220d2284cb6f12d102b64ca89af015a29f227ac053009e45648b2914e899f097417186fd25ad13265a68a06898f014c02896f88977258c5368219132905f649689a923da298c029801d0036182c50d8a2902fa10140b8907c86f702dc029804d0ab10086029804f0c1657ba00fc96106f647b400e801b003e008402784bb13b2275c49089cd13be1a1c815897c897701b48f6806f12c201ac0348053009a013c25d84c7099e13248118f690376288c83744c98cd61322267c96123da007400d804f18aa28644c5812902fa289c0b88fe689933db423f9130898f014c4968925125624bc202868722590dee306837a89870b4400544bb80a6014402684ba863b014c40d8a6d0c8a00ec07389c714420c7448291f2897b02dc1d5875489773d34869847f21a91286028804d2d850e9e1d385708143013402780a1207a06ec84344978b322cf2185d2bf04ab013412a42658df247b4026806d05d60edc132410b82160c2c0b944898c0617e4690448599a22cea238c1d1145a1d6222fc04d00a60dec95e84f488b71b7c46c44558ece5a02222c5751d16141cb8f9346884b1c2445b42f780fa020404182f6883f08f4120871487530ea42b843fda13a36a483b43ed8c4e35121f1c0e519790e5655b8d4886bf407c0d3909283530f7439781a885db4134835819503323e74767872f05d90d766e48b2285db24341ee4109a6d2504c3ca8108857b12ec2b293868467167401e41fb860a377a0cbc6a329cd054e0aa872f02660c2419b40a38e763022050cf67014206747a140a18142)) (q (ReplayFast.packedGroup 6 0x123206dc62701b61444a86859481b7036c2cac18f20d9036e313815b085201942ba863901e633f4116861b224e14f481089191ece5aa4067864f179501962149021224e051429e8627008e195c77a80330cbe019430d86352246036c73882410786002c0c7823720da20e485f40658cbe195c77a853d0c4e01942ca8b2a88eb2fdc3134065a24e10a4810867d08ea41b40dd81bd1ece019488c4475806610a481081450c4e011c93d8cdb224611d406d8e710016090411b832b217d19f6313859599b627ba0ccc627085240840dd8cbd01ca3d9a032c627033200cc2149021028a011c2ca83c1077e227c07e8945048201920ccce5d084210c40cc91228cbf189c288950d20da195c32dc18f1de9195e893864f0cae196c48a80f78cae14f42149021093e0df483680f72815196e313815b0c3615ba32bc429204239744868f6710923762327c435225518fe11f912a8c4f189c56e44f389e6446a313c8491c8d189672e855d043d18360bf821e82f705ec2ab46058876060c9af40d78a363f2a068c0d701a23bd2214c72f085236922f1cded20d910a621481690ad916f60e893468b730394699440b810e102a2b7d2f713dd15b63978ec28853021c836440b8e5e2fd41f5cc7d276d0abe3cd8311007d03760a28545223644ac2148033008e0374871856d07d6219c430886910d6102c4b786690cd61a2c23d90d1055e01922b6c0472256446c2a2814501ba438c2bf8429006615b443588950b265adc34887df01ae0f0c84a456d81ba438c2148033081625bc334866b0d021a1423d90d127f60abea9580cf1ecd0376214803301b208fc3f487df27f6218c43583eb0d02102a068ce5d01be0374068912321c63d9cab0953d0dbe118c1408491055e4d92120d0fb048244aa20cc43b0c66156c5b843e9861201d217bc36517c601d2158c3d308460fa20e0c24900b1069e2349560833318d406241838f1e1e5c2de41818a565432065c22f10ea032a0bfc5b90f221702065c5450815027e04f97311c0d019e0bf818100ce309c76681a520d1019e0c180cb16560bdc0cc890d07aa019c58d419982fe3e6c0d08ecc8307032c0c08b2b05ee07020c0c17f03021cbc2c041819656411c17b83b9121a066c766417f965606640c1817f0e5e42740d381811d8106660c180cb16560bdc0cc81c182aa264c3b5959e83330ac40728cbd03323acc0c48d148333063468a418383062cac17b890d26fa487c0b3815519d5060e59582f7121a16043978c270771032e59581c1007e032c9d18477033205ac6208c07025240640c6818903063b047c58c271fe5066659582f720d210644868ecd0332067c82383e31f3510660e0803f019611dc15841c1965610642b6856f03824df490f815502ce373c83b81c31e26061e0c38ea485ef1f0417b456f965610642b7817f26fa487c0aa958b26d115be48687c1161a374a2b6c3d50ade15b4733890d1b9d15be6e9890d19f115b60df8f8b1b66061c4868ec088331cbc1ec8cbd01ca0f567178307860e070c0df8f24860f3cd40e48fe6819734b401f80cb27460f52033c06717e9055e3b581572521019eacf8067243e4df4065876b056215b40aa8a3f13262e1c30a42b199d62caa033cb2b2b7e00fc033856f19d5019e9d180cb00ce07442838b2b05621d6417bc9e11ba50ac6595830926d233aa065c7bf0f2a2cac2f182990bd656fc28380cb05620bdc01f89531c0227848348b6b060e068c7cd4307a0d21cbc183904707720664a938ecc860f11d46138c8a85ef032ca6442b18f2a141c0bb8953007e5322065c3b502ee2cac4f085eb2b7e141c2f182990f2a1efc01680cb0c1e00fc491830705624df4a0782231d86309c6458b6b20ba415414e8f32856300fc0e88b2b079e055c1938ddb0f65032e97c87950bc60a64915802d02ee17acadf85071a5a2cac3df86051b4e2dac0e889230d1e0c2417b934d05621064099802701960f749be81671b1a48a2302c17716562784835934d165618145a785f91a1630747258c448c0b32bc6568c111c9630ea2f5c2052b3d178e4758bb48bab4f0401f42dd85ba097436f8def051e02ac103802083bf1a9c09485ff080a077a2e4c6c9129916d6a0d8cd30c8104ee2da813a8b8f176c35b84828b6b4e1c397945e8a17142c18687588b4f112c4ba42739fba067c783421d843a5294139421da33a315c10e8c39007609ce6268273189508765cc85a7043a302a2d3cc572c1a182c2d285a6843b30f457280b718ae310c3c581291896309410e427398ae583462b878d0ce209cc2da8c3d2576172461c45b58c3611ec2d291ba87b714d41ed85328b4f31342e98c3e8b4b0814308459fa81623f22cdc3ef0b1f068c6314581a47a3a022bdc70911e915ce2f793408ad72f74600456786fe1c9432082fb05f201a22b2c60b0af5157e35d86b301d223322acc3b327820b7c09b890d01811546130966b0afa2124a7b437b8b561e3c447837b27a5042e0168722802b07449298b951cb2005426e8641077e465c52f4017802e042a238c01708e1153e00b869685e3005c178454b802e260224cc017093106b600b81ac8a2b005c56b4509802e20ca27ac0171a95137e00b8cce89a7005c73c44cf802e2b32264c017143d131e00b8a0c890f005c2434385802e0e1225dc0171c51128600b85d4892f) (q (ReplayFast.packedGroup 6 0x481400b9322818b08b4053c24102c20082029c05f224e10a4810861b000a397424d8735018a3bd421e80a701b90116004861b1cba011421c80c4808b002402f89ee8013017c89380050852408472e80f70702151489080c7008a014c0028fcb2b0e00242f140c780be449c21490210a8a44841c0853d086210b40634045800a3f2c2149021027e02247b3805f002a011487d8319217e449c01a80471d863b1c477800b047a5adc933404580be10a481080f7070200147e5813f006a032c595863522460efc88c83c32256002c388823f0089032e21480cb204103de02f9127085240840028fcb01f2035c07b808906fa01cc7b387ab0197071c0654073800a397403940f781ae017c8938429204200147e5813f006a011c12084b481af017c327912681970efc88c40c789e6448a044c05f224e001406b405f80be0052039c90d1d8d017e02e8633225218dc89181630c3610a481080051f9604fc01a80471cba3b0c76380eb121a55d47b3845701aa30b42409121002608b482184332255017600a8163000a347c7634053921a031a00cc035246a00fc401957e802b3694002c0150c4e00145fb9122802b005431380052246336c00c84290c6e0e0458a40158c4e0014891801120da336c21489192d5100463138005224610a48108011037e06ec0de91291ece446431a80fc802310a481080fb0c4e001489180f3002232c43138005224603cc00c815b085240848938041045e0e048908635087257fc2498de709da1b5c24340118022449c3138005094a448a008c80900223d9c00a911b085a146402980052246189c21490210c3618d467d912880a7218c00291231cba063c77a953d2ac201cc22b82b1224100560029123034e196a008c429204203ec3138005224603cc0ad8089002a017406780d31dea438c008911b087a11a4ac28021282a0aec01381e107f5004600291230c4e44ac407884f101210a4810801121a2017c890843900a643ec1a2836080bf19ac06540118c4e001489180f302b610a481080471cba358c122843922420f4c06580110cd207a411282b5055a234c2fe4015811210a48108145101a1fec40480fb0c4e001489180f302b6011c7548299002a438c8959405217e0924010843d0872446c890803907a6032c1b180110cd243440f48224802b10a481081450c4e00148918047225610d411f94052a320ffc85f911b16f23bd2002c00520da189c00a80eb0cb5005607b8f67000a41b421490210376005400c81112252170c30f86070f862cac02f85c71b99044600a86270c660014836818f184e3bd207bc00500cb41b472e818f121a3bd202fc0190c4e056c21490211cba51ec10f8ccb005618147228d26802b0014836865b000a41b421490211cba00544868f670376027200ac4b113de189c6138639224e056c00a873b03a214bc08e911b004611646c8862702b6047401180af08961ae48d380292236144421884292042051400c80471cba243430c8f670faa03540a083c12242514c0078cf2802b144425889ef0032189c8938431000a41b40ad84292042397400a811d1472008c05180af08ae24347b381bb0282395c6879120802b00643138c27000a144425889ef224e10c48368429204239744868f670376127c2a291211b9a12c431c84571cae11ec8eb861916c2028c00a967a800b189c93d950d01fe074402f8005197a18cc0328ef5011a55d4ad989d50976080c2a84065800a03fc313805f24f619247b380d5197a18cc893842920420c44023803322563b8c66f9410800b189c02f950d0a2249ec0e88311003210a4810807d019a03c407280eb00163d9c77a803308ba019429586332236198c215879b06d243ec0a1823d0009019628884b108524084023912713de051421881412242495420b847b0c7e410a02fc627096200640ad84292252187c02f83810c722c2c0f380e52d51017e31388491dea44a407f950d24f610a4810852b223610ac0a68f6701ca192200cc62700be0064032927b0b7a543206dc61d22510196836805f22360064893842d00ca186c28c80f70cb5019683680650852408407d805f22360064893842d0a7a189c0ad81990ade0df2032c65f0033017c88d80db0ab644841e980650a5a3974465855d0b32144421490211496270419390bf21f6050c11c8627085240840238cdb184e448c00c8ef481b701942cc862701b616e47b340db80ca017c88d859901b641b423a912308b210ac894852d0a2214f421490211cba12040a695371dea4484046817a81b701948948429204206fc2cc862702b6036c97b912281b7166430f8b2a80cb017c88d853d0c4e10a4810950d20da036c21d84412242448c3129129037e0194ace40db9cba087c313950d20da017c88d853d02b610a4810855d0ac205fc89491210c6e06fc1e991230222019623e885f1156564a02fc53d0c4e10a481080650a56060483680fb01b6186c31b8633224644a40df83d70ac2448423e9593115622b442f880b10e255b409683d100be59d422b955087af019472e852b043d036e72e862700ca14ac21f815b0c19019606d842900ca15d489491270c4e18746138ef5031e41b4a868a73088a10544b983f72d4e319206dc42900ca15d421b83d70c4e397406d8ef501d618e423483f92b0a5054a1983fb088a009401186dd0402) (ReplayFast.packedGroup 6 0x3e2a088c34306823e1a00ec38f003a4b0a05cc00900e200ac06683c3078204444e9896124a647d4a09919f0d120bd49c28e09162604b45728b39126202e45904111801200ac038817703c64bc406683c10221031e07883c3018e050c07e40c7805604fc0f1814d00e200ac06683c307820bc4757817b0b42504c0bf819929f24d748c3830d240a00bc04680c68333078c015807125e203341e083a70012068c7e7417fa4a64de401e919f185e4e14232417b8c72078c12a80712585031e063863904aa4b0a0b7c3b1075630d20a6c07103c6014417c817d0c72594c9614147811a100206dc0db205903766758db115f901c61e0802b028e49ec0f1811d02020e3406681430052088c02a82f10b520f0c984814d00e2001441180dd02b343fc89b879f227505363b783f52aee580a038c3c124a60f0c98483c10056051c93d81e3023a04041c680f1019a008c06181430052088c02a800519d61a2417a8070828f050c17885a9005603341e183c1028e4c240a683f502b2274c4b0925323ea504c8cf817702de00146758071a70a2bdc0388e0882df517c338415982860bc40a683f1028e00ac06683c1000a3b1caba8110829b050c17885a90a65051e0a183c105e216a40a3922126b9051e1e080cd02860bc42d481e31d5e05f428192210715050e015813f83c60f04177813f24f60474080838d01f504fe177802b01e20f0407d8ec7026756cc0914113871a0c349b441119046025a07dc6890011025e83b81891f9d01b677c819f1f9d01660e18f6e805701640f183c301f601b402c81d103c60f0c01582f500a20be427380c52d7e10fc31c402b80560f049d1806d0786016406681e301e2025c4db811f07d2092407ec0690f69025e078809702a60e9c55483d50186008c08f833715d203f43ab874b1dba25fa07ec3a702a644e407e8aa103b617cc40c40fd87aa030c011811f19f1025e089833315d20d1c10682fc80570f0403683c3019a01640f180f10fae48743ec874b29321aac35c8337117e047c17e802b03c20a14b3892c280db0f0c0a980cd0cee01640f183c101fa4e8c088809700da274c04e812d9d0612f46d0406d82a603c4036809c812f18d407895270186025c01192c3023e25ec6bf8ae905f901b61d4806d034606940c88f9b1d9a044e08f8b75050a0fa2088c3c101fa4e8c31983c302a6033402c81e301e2044408f802301861ed46758a9e82233b0c07ec3c300b2078ca1f833311de3b1a07dd43f12aa05da07cc9ed19d5035e7068570814f12a4563816b189101b61d484d080b30f0402c80a7172a22fc17883c303a214c4ae580f902323b8c056874f00ea028c9a3872f019a19dc0f180f1000a01b427382f50ce218e430c87e108ce512c65580251852030c675847280db29e40fb8287050a01b431a84a3099e30a46758aee80db18e43eb825501ae037202cc3c3014e074406681e307820b3c2bf85a900b218cc2a785ab00da070445f94990cca0c143eb8177000a01cc39f80892962051c356948c81f3207c19b40f7a4420cda053c1e3014e01b42d483f107861ed405d80050786035e0d28191080e55d406b40dd986616dc5b340db868a435a053c1e307860f0406d852b01ba0bc402888bf060a001407b94152b66029a06ec3c301b614ac1e083f507e20374a4c84c7282a03de3da80050e7e069420340dd819a03c41e081ef2896474401294730e5e030c67580d10009036e1e1833315d205641fa82f081af420c83380cf8f3e4222066c1e300de033c2d483c1019a4e7416f82eb0786035c004873f034a064406d95b3080d036e053924c81af078c03780cf0b52537a067c2df03c601bc06682e50786031406792c281a328f454c40cf89ba1b6c1f9846f08f20244ab940cd85be00243449227019756cc76a40c799364b0a062c9c3023e00a4a2583e8814f01cc34492fd29361cfc044868d03224222044cb6d07323142039cc5707322dca032c19114dd018e09981390a1e041c4cf40538206125c46f40198f6e0062022c49d1372157c248404182be35ea01acad32e6a311a018c7490a0e0cb200cc16f16410056072815b27460474011830d27fe030a007c16d02d60ebc6024009801200140689094800b00240668e5d00e63d9c06a80cf01a6448c77a90e3000a18d40078015243e10ba00ac9ff0bfa0a04469400f8e3212542318a00800b0024039806300be449c2149021000a3f2c07c813f22520e04b5480411022227c30e80308013017c00489ef0012017c89380db000a3694004861b006a022400a91210872017c8938429204200147e5813f008e03cc2768457003214f42c291d7082e446c1e8800f014e330200cc0090c3603cc044805f224e10a481080051f9603e409f804701ae0064b6c8240802b00d40228f670012186c02f9127085240840028fcb01f204fc02384270a8a236c89480890032005407980532236019422b9471100a218c1888897007e1e6c2c9406581e6487c276403580be449c0028fcb0a360114214805f224e408403291210a8a11ec7b380051f96035c64487ab01e65aa4004861b01f204fc023801900a6446c4b7886d10d6200444a8113055e164a00cc03527f61e6c00c40658012017c893849301b5011602f91270012011406d4053887a0312022c00900be0114890805322c6019404994eb02ee))))) (q (q (q (ReplayFast.packedGroup 6 0xbd427096052a0e4faa0d3c01d000a18ec6eb8d2d05ea06a41de81a717de5ada0d3c0050c76069c6eb95bf03d6141c17a82f905f606b20d4c0050c76069c6eb95bf03d6141c17a813105f20bec06f81a9035b096cb2b8adc835301548da83d91655069e016921c8333229c1768b17035106260c48ca70bba327a0c4c5e50bbe33ba0bfc64b0e9a2d0a0bdc0ff13aa26b20aec37f0c8213a4273801e80870dfc0bd82a30b56385401d864109d2139c0ae876b0daa4b4ca98804328bd05761b5876b07b605744a084a110fa028a0bdd309054505661b7837102fa159a055c0b308da161a054c79529a101360e88e590dbe07449a7804d04c606b408c84de809b1b7c9a7828f0526081c05480ab009a096a0aac4fd12d9053e3c692d2829b001439241438db24a946e08618827f18d401f413d9d1e451c211914c8193032437d88cc80ef1be400e916f00ee0dfc95883bf003a1c943da94631b36510497c8b7080ef1e9c38680770439044e00e872480ef1e9c00e80770dc61a2437c801d2dcd01de0a180770f1a48ac2ed92b1073a0b1c8ce8113027e49fc16c814d285a053c6418c0f18e2190c3b1813c829f11ac2e684470a76190c3678c1717521a84558414d98ee1734663413f80ee05344b94113828601dc163919d1762344c60f850110aa211c09f814f19e2044c35a8f62827f190c93f8ccb05b21d8c678942d027d053e3c6922b0c1e182c2d24143828601dc543814d8b561264320414398f601de03b801d842a007209fc7bd1ca904ce1de8a5682270eac3c34097805a025a018c741006104263df810881fb058c57940f985222952078c07b049d039e3e0850a81bf0f1c00283c881bb22bc1894095812a0b0a062c389070902e64658a14812f1efc4f6406d804615a2035c28313fd00ae25b8f5e803b0bec17c806b00da00ac07e801d05ea025c0af88c1018a506a04bc2f5000a04c2036c5af0b620082035c00500560bec17c80fd003a07aa015c2f905f60014015806b05f6007c0158503077a01b41c5874b2572567a036c36905ea03ea015c371003a0be4002817d06ba07aa00ec2f905ea0bec0db879109a600741de801f0f5a1d0c015843911320024344932d071900ae3c882fb05f2134c00e87ad0e860bac00f8413233e56841de92d305ea06dc56480e70a7a0014281838b005601b4316862b22c62d640968377075a2e62036c79b14c213048889091222642ec8679117029e037c01b823b00925a62015d32d0af215dc2078614803b0bec17c84d30f69003636b846e800b003400e83c3078200149bc813f00da00fa002c177001a00741e080f103ce05543df802b000a1cec07c8ad0800b00ac00283c1001a500400e83c301e2079c0aa8cbd012e04b417a921f24a6518401f87d92992556c15c8e27083a037204bc3c1001a50040aa92530f7e001401583c306660cdc3a580db0ce227b4142820d185e33ac5498df080db0f0c089815b12a90036002802b003a03c41e08cbd001a036c16f80d702ee025a006c0f1003a32f405c800500560f0c1e0895500da0b7c9ae918719aa04440068143026630da0a1d0ff205a44e47e78f6f03920c5c559413383f22e42036c3c301e2007465e8955000a00ac1e081b517de04cc47b85ef00da0ec45c89323244e04440068272825b2d442068b48822707441e183c129f24f049ab91d1060a22fc03a8eaf09ea512a06dc8291815033645a91c4818b4bbc062402b8056056c00e93e480e338ac5b3402b87860f04038802b29f2031c0028b6703e631bc1c782df2b6601b2063c087022500ae078801d1a6600ac16f807107860f043da81590e7e0022015c07107860f0487f800900e200ac1e183c1018e033418b8bd8818f00ac063807107820c0c09680db042e050a06dc0db010e062483b4143862e0b3c0c4926d0d12215c17a8ccd17f904b603883c307820332063c07107860f0406380091c12033633b815301b5031e03883c3078243fa038c0f107860f040638071019a0024096808726d2008c08380c3071a43348338f5f06ee0a845cc412d87820f0c0638071019a04b209fd37b28c104b676c9016819b31bc8cf94f924a635c42b8407180120a6406383c3078201c40a983370e964e2409f9017069243341598f5f038e4cf2038c2df018e00ac1e180cd063642e4038960b219a00a41a49369202d04463a189b0819b0b7c1e183c102221f0c0668a7f29f2489cb0595b3217209dc77741118786044400e9017069243341598f5f038e2b04981919d007d031e01583c307820d0c06382df00120c5c088812d12aa53e491393772c1656cc53f900104ee3b12096c0c705be00240158317078604441a1812d2b66067c762413f87420e8c5a1412d878600ac0048317018e04441a1812d06ee3fba096cae507860f046f282b319d50446043941302a6489c47580cd819a0ebc1d08bda819b2ad41d18ac0818f00ac06383170011031e1a0834307860f04063895529f229946378111075603345604111970a0336a0080872019031e1e183c1019a0e7c44983a124a62a6c8cf80c6819b0f0c1e08b9907562ad433b80c782a63792015c02b01730074078897080e3511416f94fe80570f047e78f91078635da00ec0f107860f040f180cd005601c497880c70c6a02e4a7c8c6f003a021c00481a31d060a7c0888fb5068a) (ReplayFast.packedGroup 6 0x56fc30a8dd680370074182808507224a1c0b2801b06ca0bdc4aa8cdb2a1a4bdc26b844480370074182808507224a1c0b2817d004210e426a801a810b007418281d10d8a09b4130826b010a4ff407a81ab09ea008410883e100ea0cec01783bd01fe4e8a00ec16506ce25540ad801d079d07063e08201036709b401741ad86d21ed40b2c441060a06b419b81650676092c01080f31b4906b60af81ad08be05f44b941ad860a4a7c17b41ab849a22e20d4c90d1a6d062e07589f68307598c1339646820b041469b418183560ff20b3c23f046243720a4cd750c7a2caa03fc16100fd051e0ae87b4827b09a44de82bf0591048e0c7818b1d71045618381cb039a071478d41118862410c2ec8e70821b4d3497c845081a72fac55e85f50bf22f9497c8bde817b3ac40388a9c80ff0efc03f80bd018f051cad940bd9daa01fe03f80c7017a3bec00280d301d60efc091800900ca4e12069c0eb04aa02bc011811d1d85031e03f8efb000a1c94b7f817d282a092cb0d407f80fe0efc002810100121a2414680c1288a382406980e51d6101fe06980e5017a0dcc03f83bf000a00240869187018e33ac0da410d8d1238241468d8d288a5884411829a81a702f41b9807f077e0014010810d022200240698d8d230e58844118cf8822325ac99288431806535a086c005051a0024069c3bf01a502f605e8009048e092c03d83bf1daa26fc00295b32aae2434130825d022102f61b7824700f60efc002810d024602f4a93800902233ac4704410d86e65c2c1df88e90012034e34481b5018e38d467540bd877e00141258247058a460c07d407f817a0efc002817704ce04341b980d300fe0b0a086c07b15cd034e00283bf0182039406980bd2c8e099c07d40bd800a0efc06080bc81a70dcc00283bf018201fc07d40c184ba0a4c35780c0817b489c07d40b98446476445b407f800a0efca7c8223044e099c91387032b7603942088020800f00c4130803b000e01fc07595572aea02e4a7c935701be19d460c801e817300ec00383bf0f6901fe1c78391077e1532003c261000e0e443a5966b0f821d0c030ca3b1d85001e01880eb04c2555c0308007010601fc12182071a3e49ec01887c1121a55d40468087007603ac1309205002e0e2c1da8031011a05d408692052dfe1b7c13095570f8209bc06f800900160ecc31c84cd2b0a194408a8edb00d61c2cb78845b090604f40b34007806203ac130955700c255d422b87c1121a021c01d826f01be0ecca22884912aa02e4014810d042614dc26295bf03c60bc412a842107e6359c004800b18ea3b6c08a80d302ce04440038481017a410c0a48dc282cf443486d83e7070504567bb8f5f1efe00ac78c851d062e2f42088cd6701a607247c88dbb1aae1ea205cd40b006101860b083bf04964d5c1b9403b806203ac130803b00c20efc8c3935715f6555a030c163006203ac13080612c4a259447d95570dbe1b7401380230722362408e881f258501860b182610f820184b3583910e861d2c51c8ec280c3037c01895750076058c1da83b3070e212468f84a52dfe018405c8dad0346002205cc84912aa12940b18d1f0f82243404687472c4616642d0808502ce08243ba87590172155c0c181db06da3682030c0311092570a01dc163006203ac13087c1298204441c89323010e4cccaba95571092347c252803b0b4616ac2d98069240a08247d1845b232a120c4648c2f013a368403083511fa604a428f8cc2822300c407582610222007c1df843f230e07d4aab40318062028ca5e8181051900c601880a32c464df441b4031822a00c41308def1af906061e796230ce9045608a8261297a0a340f8838b077e0984a5e828d022a07c40d98390822b1ed401840ad80f620da051c0310dc659ac9e094eb00625714a86836904c25af46f78d8f1b1a4c2408a87b503020b5a018c1ad015a2554146820704c200c43a583911bde52f41e7950d240a25cc17885a9171e028a056c26100621d2c1c881ad032602b20cfcbed183e0d5c68e4115998a12bc27540ad84c200c43a58391264606b41e794eb1bde363c6c694bd022a129407980ad095e0d6412f92c2822b0984018874b035a0a34a5e833d264607a400481151bde36340cf81a90cba4b0a0cfd4bd04c25af40ed8db9033e36b2056c2612d7a37bc27780832c4620da018c031038206b413094bd051a02b40c9d27b079d02b640e947d072202b4109874300fe1932018c1c1035a04541308def051a1f04182820712a6064c4b983cf02b600c431c84030177120c8f480ba83d30024777819f1f85076e6a48c2f16de2ffca828bf917662e020e0c1ad12aa0a34a5e8d8d04c25af419e86790dda0024784819f1fbd06ce41c93b6835b0a34a5e826103e20e2c1c88839077e4eda0d4c3590cf5069e2b58e64822b36341da811482632c0c63141179d7a244478581b307dd0456b58935c820346d499281010719029625c899881331efc0524051803a0bd417c80050262057c028835d087e1ac404c800d2cad026600e82f9000a0bd4098815f06ba014421f847927d6367c2d48972803b0bd417c801d000a069c04786410e361384b02871902fa06a408b8115013106a600293b6822f0be4002801d034e023c320817d0e32138417a96050e3606a408b8099a7d626fc04c41a9800a00740d3808f0c82)) (q (ReplayFast.packedGroup 6 0x144b08d3d24a6585c11580bc818f258401e81750c82031c4b0803d02ea19040388005027a3b0c01380df013a013403f41758c6a3b9c31a80f9801206440ce905080e3258401e89d3011a494c07780f90b7605243ea86bb02ea53e4002822b1d622e4403891d100fd05d64b0803d13a602340bb80ee8293258407780ab02ed04f6242800a825f4cb4935932a8217042c6804119819246e2086c3b50155042e6178b3b178e32dc03e8d3e81fb1a946e640f98d7a0602055c0f90e96259c1c5943701fe02aa07cc74b071903be0c0941319d502be1e594eb1d6102ae00480ab011756cc763407d84321bbc0ef4069921a024c9db811902e9017e783915508ba09d45ad40218ce600f4b0680208027004c03e815b00be07942df405f8026017c2d5852b01e603ac16b405f802607948c54053a10e40f40dd8f80804306246858a6719e9004e65e815b000a02bc31b801301be01fc195801d087e1dc402940138c6e001405783bf0026022c295804101a601a2009c15b077e001405786330c6e004c029802101a614ac23c965519b256cc1aa86a501de0ca41c8805f119200f42e3405f80e6017a077c15b000a02bc31b83bf0026014c01080d30a5611e4b2a86a506aa56cc3198521293203e43e98483119201cc09e40d3a8f6334c10583e880a716a45ba8c9a8027056c1488633000a02bc31b86df007605ecaa380530042004c03482650b5210fcb29947b19a659543b6844d0d8211c406994c70cf61e6401e875281a74c0c24188c90ea5014e0ad8005015e1b7c31b808300a60b748c18cd3048614acb2a970e80a7001436f8633007605ec1df863707761efc01e934d02163f5c1ad803500a6334c9c285ab20d6034c83140538dbe07449a78207051a526402940af815e55d40138972815f129439284a5015e000e0018db8815f34cc96185a90a5618cca1d84a5015e49ec0bb93b30e8e0b8464740af9a6618cc25280ef015e4d34981841b281d03be6e68d01015e20940868035185e2974b9040af8e8e2a12045cce908f2022cad14027815e009c96140afaac250ec05780fd0ca618ec69b814902be03bca8740af8c3650ecab08009033a064482880eb02b6188c3198653015e001484090830a22008c0058431023a37341888ceb077e419c11e80cf113903f6013943b2ac200246e68191210e3fbc0e48f38804f1664000812f0c7603ccb0280fd015e009c011811d03a24d1c0f089fc82a31cbc09140d396de034a0a5cddd05d905060cc81311092166a085c6f9021504be00086388223315c1818c2e81c717c41af906a818304dc07180c08207056c61393e52d7900de30592f9269a00dc3ca81e30a1a18e201bc5990c6e1e543df83b5006e36ba046d2fb163900e6af995bb0c81005e22482cb1026205c90489090b8a1cc4b8940018c12186c00080391dce18d4319840b1dce0024add81770ba2173c0d281a3002e3b447538ec51e063c14a86927b02b60504283858d28d6474c77f4017a40a05dc29e808d2b66212400b935d1fb63f647c88f19077e052c21880d51f86164444d8871289e132c7d882851b5900e60008ee7007200040bb860924f656ec03f800503ca002c0048ec701be023476583b3034623ec5d894451b8502ae6f08b92807300040bb86091952182c690803902d24f3c9e08d1d00122ec43bc819d22e500e6590860b0c12176c5a18afd041a2cfc93489051176173c5828dcd0412166498a87330c822ccc59d84b10d921a3418f40018c1600045a18001013a16646e693150c12176c01c93eb0e661904b7a8469268e1d6c3b58b3f15fa2ccc59d877924d21b240fa40398002082201bc5b528f6074408140018ada182429e8001002337e409181910021000e0d280088003186c39a800319d634dc31a863301d637541df81a12106378c8338fef1e7210c40a88ec302b60014005823d022200e401b800120f2414c13f82150b222254403812f068a416c0f6828b015508562e78a2e8223035421881111ce202dc28887a904de2dd20d0c1910011048e0918fa103423b4a106c205013908263048afd0c162d0c31985db000a082459d820d279e1e4403f93ad013908365908b3f245e002c4828903117622c42e78b05041a1a3459993151b9908365828779126a24c429e861b0d962bbc98a8b330d9252ec3d1831f02a208f47424209800a18d439242038dfa0b9c38f42019a8630ac62a4045808a0b020d9c8e303660e4a0fcc3bb01bd03d650b92fb01ea0a5a0fac68d065d07ce0f98489195229c465d41f3964217dc5a141f19186216ca7341ef8c7607ae0028006832f0bfc3b087bb0efe04a427e8ad9108a48240cb88e083b70a1431741cb8a2635320dcc1b91c3a42a20dcc1cb03723fea0d6c08728ae18ea0d5c0eb1d8d05f625683d504a23cda0b2c72f07d504f601a906a81eb1bf409e40c9803602ee028872481530a445df40858f824b740748991019100761b383650041006e00d80850152059418280bb23a2037c45f836708be4ff4002801c817702ec00d808502ca03d41df81ea81eb02ec00d808502ca25545fb81ea8177006c04280a9035a059426b84e10a1202ea054c9bb0c25021600d8305076a539406f88bf29e20d9c284802109aa184200ec63b12e5006e0548165010a0c141c8801b01e613a426d801d250e03d430a844481eb) (q (ReplayFast.packedGroup 6 0x2c1410b965b01ba15ec03780bf084a2a64a508ae481eb0da455f82ff06a601f45a180e916721bac3c087b916661d9407a8b15023a2cec8fc867f120a240c9238847274a19b42a4834c823b007c1b880e9167201f45a1814706162cac27284db0bce2bbc57e888910f612ca07acb332b420da455f82ff003e0dc41a980e9167201f45a18791040a2c1407a8b3b028e0c2c59584e50ba62bba07ac78123f219fc481872d23bd03a603e8b430f1e1eb43b58ad1160a03d457283a301d103d608e8a9927862afc56882ff00fa2d0c3c2878f0f5a1da4599876b160a1ee407a8b1509f20c8a07ac11d15321ed4ad0807d16864fb457e86f102565bc409a81f301e904d6568807d16860e741d6812f04ce2aba095c11d15322b443c787ad0e8601f45a185db01ea0eb49918aae81eb4f0c55f878f0f5a1da459981fd15a20bfc03e8b430f0a1dac58287b506a61d6c07a87cd120a240c45e884122d6145c190411d8f1e1eb43b58b050e864d741ce80e981d203d63c787ad0ed22ccc32193c3157e2b4417f807d16861e143da83530eb61ee429f96091206085c8fc92a9167503c6266864081d313ec590407d9dca03c492380e9155e03545728ad100fa529ca54934d15fa2c542ed8b21089200640f8407d95a201f459d80e9155e2ce43379579167e2ccc48f814e81e303a455788571dc22cac06a8ae50032230c56840e99dca0edc012407d80fa3b9206ecdcd16862c543c1925b0f7224c449a8afd0dce144422b80dd062207440748b3f24d2241448188bd1176223445892fd1666190c364875d0d1a20f4a1097330f460c7c2c5858909ee107c25f89330fd649bc19f855281d32d0c58a8ee501d22bf206ecee516862c5492d8afd01ba03a68ff8905248e0dec59c94910071037655f8457162a1e0c3dc89350a222cfc3b09269120a240c45e88bb25fa2ccc364868d107a508406e831f0d261954216858b09fe12fc11b8cc081ab0ed401240b583721c7201bc0250c16166401b863a8157014417e40a390b2205442a888d0a4618a406a404980e22cfc5e48c330756012405582610f82353ca6d8785120a491c05a966b052a05a469c95791a86028c69681d922e6175c65c87391921028e0558049016a59ac0b4831118662cfc5e483ab00e2353ca6d8907102a240c44688470f0a29ec53b82d505a61ba416780e901ea028c00080f11a0a1cdc09491750aa6151c0ea8427053a2b2c1a740a3acd6028ca9381ad062902d66198b3f17920eac0388d4f29b6241c40a8903108e012405586e9059e300417f80b501d203c4018952701ea066463e831481fb06640b2814081eb17ec68e40f18756176c0008d050252490c14e81d5030a074a074c1d7000e00040048d05032245d205acb3f1a5a00fc003857280e32cfc5e48c33075602ac02482cf021a01c49b083b51a5a00fc003953503b2426c2f68cb881572f2459f80ab18b630cc0b582570dd213c46a740ab97921ba459f8c5b1866095c1d2816b061e216440a80b51a5a07644298cb90156035609485e9039d02d612b830f10aa211c18183a5016a0a7405b9243015632e205ac257061e215c8ee83a5055608646a1934d2952176c1548d0481574be4682404980922dda038c3b500e101260558049167e2f24004816f04a61ba416886cd1866353c3e38b19120a32e48ee88bb0ef60a9c15287171a8602d418084b10e02341432584ab1a3a110c41f409fa1c2027caf38ef08093176c0558b3f009230cc5e48d4f0f0a0ebc168825323562c641808cb8809302ac6a7870d167e34145e482530dd20b442ed826f0d9a1f2c567877d120a14a48d58259105647742198049046a09ec15380b501aa130c0028b5d027204cc0048d3715b60e6c0b48acb22ea30ca063c001007d02ae05580711a5a172c68e40bd83a20af2055c02d00160b445e44069801600b40124057ac3200e697e8b32804b00e4038930124a6274c3df82eb00ae1c9431a80f5052e05e416280252a0500e60558071260200e431985a90b5a02f4037806901e21f22034c071260200e431980ab13a61efc39a887300d24faa01cc03900e2031c9c48149167500e6055807127121d24980873b0a621c1c4e987bf007210f414b80e909de09a4230403993a601c4980803901564e24a2f80c70e0e58846a4873b12c2494c5b087bf0276144430d86411aa2056cb5c800501fa00940118269023a55bc188812b1a021e7c88240c780e24e2439d930112c2274c05587bf027600f40638149007236d431a8005150229bc0de8dea81fb03f48ad913b207e1cac84440fda2a249048ad40c792c22c549298b3913a62bf403887072c422cfc34380ab2712258439d89d324a62d84202915081570274038938901564c04383962124a625844e981490ea600f401c87f9018e03f42278cdd0d0e339207ec20101fa316c4488c3c81fb05c483b90830742160c61940c78d3a332a05ec06f079901c64b089d300e219c405e8149026a4c84a078db4817b01c403ec6f900a203f2038c07124a625844e980bd178e32dc69f8d0100fa30ba05ec071167502360b881f080e3258401e80bd00e218ec06393ea80e3274c4b0803d011a01c492980092802001406880df00fe07849dc847708a62bdc75890dd207e36ac89d40bd9dce274c4b0803d011a01c40028177017a01fc9ab813c817b) (ReplayFast.packedGroup 6 0x18ec03f87b4802f30bc04480731a9200dc6a681cb002e182459d83af010618ec0f78b7323d2079400283bf00fe4394069911504ea3bda041c0730b32020a00bc073196e020c2cc80371a9a30bc59d83af011234640b680010c76075c2228125002d00de03980370aca1d4a044cb3b1a3201cc2fc85fb1a9a4be465b4073985e2cec0398d4d011204349bb83b524a61f54382810a811302346958c570112028c6a440739a32022c68c8073178e0ebc680860102da088462b93c117fa065c6a495b903ae076469584c90ba2323a039c3af1a32340427e86010f1605b46f98cb70f861bcc03991750afe14142e881d701e2323a051cc2f06062cec6808d19074217a427e8c6902e21f92046cb3b185e3404012839d011a27cca538c571a7e34642fa815504320edc5e3408d996e34046178b3b1a3217fc0128449076e0ed45e3808d18ad022668080971676315c61783a1022234ac68c817101460edc9368bc6810300b406f407592aa0eea039cd4d1a021bcc27e8546805b0024002811317ea4fac07a80a5005a546c03a8d3702420a0440e8080805b0294002811327d62fd4004802d011201cc16f80ab077502060408ae48157001408993eb00122fd4052808900e60a0414480f500a203ec016839d059e59ac1c8872f0e8634dc59f87fd0b2e52343308b3280e703b4028802d073a0b3c9a880b322e201cc1d9839101560c141aa40a5800a044c9f580f517ea0144004828501ce489c3ff80d08113001408993eb01ea2fd41de9291287634dc00f4073a96201cc39f948d011101d61de80750ea200b44d180a4822700146d28009000a21245c940fb877a001476b40f5856e549a073c24903b5029607380a50b9e1a72073c91d127a0fa41de93a2812f025c3c680252d8d025e3e180e9036e039c3c680f50796025c4cb40f580fe037a073d3c90f7e055c012959e81c7530c34f40d39d964742060d6d901bd02e648680e30f6624340d2891903223b4a02ed633018500f647b85ef036900d607293690046030a010c52d1495004e01d80210c2202e401d866328321dac010938702c6079c07580e526fa4bdc009800500ba184c0bb8077007a46747318035185e030419c93851a5d0306060938500e607dc19b8173061256a429c8ac281833f941a290548173008401d86631622184a010c03b0cc650643b5816303ce03ac97b80130042530405c85e101821e3c38080e713962baa060c16325ee079c07284a70cc650643b5801307bd02e60b1803b25ee079c075866300425304339800512e636044648504804305dc0104095a2723e040e3903c804300ec331816303ce03ac9be801300ba02e404a934d00ee4c0c9189387045200d4617802120b241941a28fec817300f404ac5e115d500ee01d80950b32004c6d740958c6e053401d8633012a004c0bb8083007a05fc7194095807618dc2d082f102ee4b0c04a8ec2815f073479c409580ba034a041c08b1a3100ee04185a105e2166431b805d0076034c961403b800a00ec031408b8b9e338a041c0050076004c031407b9a5e2bac47b81b50c02228a031c08b1d85017602e800503ca0efc03f8365003a168421f80131b5e00ec8e894f90c8e15f202ecd3b00ba0374331405d81060da40e8807b02c64f941df805d00c602bc04a925325f24dfca078eb0812b296404a40af83ba4e8c9bf80ae812b058c9f2800b0e4a39ac899913b15020af40708433047e30bc59d902d008e4f9400581271a3e0b6c77c4063801607443928063012a39ac899913b15020af40708433047e2aac617895912b640b4093931c812b074404a87c12746474418288cb0aae53acaf08db115fa2e241d781ae812b0ea413c406383a2058c3df925329924be43ca87d500c64dfc2aa855b281e1aac0b383250cc2158c8ab913b207e454486290dd1f0611fc13881c718c1020e69985eb2e1501ee07a816327ca0efc041807b01ca030416180fb29f202e2041c0f511d6058c9f28725077e15fc08980830496091c1b785c1012a0b140c180092632460c0968b591c2e38641d7913b15020e540d3411389a6239a07ac1630da2058c0f383bf026e058c9f2872500124f04075865900e503a603e8b4281bb0da403f40bf8d8a5b8a040c397157d01be06f807f0795007e00f8ee4807718cc01d401f803e16ac04e401f803e01f45a18ad107462b941d68aaf00de4c8c3c887430f5901be772801f073a037c00f80e916720da41b7837102ba2afc59d807f15a22c5403e8b430f72190431d84030bb62bf406e87f31609007e0748b3900fa2d0c3dc801f2b421ed41b48ad1157e0bfc03f806f162a02fc444890308aa2c143b580812e5e1902040c0e915a21ed41b48abf05fe01f45a18353167201fc0378b15017e2224481884714a6596c10b89051176007c0408139165603d430b81130c560ecc75b8ae4822712c421e84d509362cec166852725262cca07ac7e70c4210e41d98ae5072e150205fc5db0bce18ec595406f95a21ed41b48abf05fe0d4c03e8b4301d22ce43c086450f22081403787ad160a04943ad834d108a2314590406f8f221eb43b48b332b42007c0748b3900fa2d0c44c91df087219fc0898b3a803f2b443da8369157e0bfc00f837106a601f45a180e916721e043dc80f50ed21eb43c88b15023a2cec8fc89031202211c22a916d14a6)))) (q (q (ReplayFast.packedGroup 6 0x41c03696b915e24b0a01ac03504ce024a019c08b077e0014025803b001e186c00f908320ce002c8438ec30e5e3fbc02381c90a863ce44868ed300660364198908880bb0ecc02e404987660122007cde3001e022c02587450f821cf401d83bf0f62029c7498e4f0f3e3a72007c7c10f7e007c0558e671bba003c62c40ab9902007a045c01f173e012c31d801f01160f7405e8019009618f4055938724fa168c01180032586138c8d38872815716649c3408b81561cbc04540ab921a4eda025c56d009501ae1df81528097022c02580192b3e01ac97b84a50236058407b406b8116001400f806b011602ac002816702ba012c05c80ed12e502e609a8099077502ae045801f00ca037c027c0e52db1012e00f804b015602e4016959f14e6007c9be921f28fa030c2528d33063a03140878973009e01ac09240c59b6e0b5a061c0ab017200b4acf801f28460e44061815b25ee01ac0b340c38a0e3ad406240b9ab3e007c067806501ca0f8c699810f1d6a508c0d940ab8f82007c05580b907b902ae01b85e1003e014c1f18e328117012c00f4065822a05f2030c01f0bc2184c0328e2280634814b11817b0695000e3e0808b00c2176c0168031121a007c061826100e6000c05583dc8007000c06180732e16022c03085db003e0ecc99687f08117030c03085db0006461c00f808b10f24ccc46b40c380c2176c0f54093810e49ac9b4406180060184130808b005a0bcc66a80f480c3000c00f87c100c200fc0494061803e1f040308093800e00c448680fc80c300dc000806102f21862030c0610006024c056d1b50325024e0048da5027e3c72030c0930002000c13087c107221d0c3a596eb003e018469b409381161f04486955902ae149404580932c46000c3e0890d015a030a07ac06f01be001400f812f132d01c69db8055026101ae4648a6f037e37aa001d66b04c24744016806b12aa01cc04e884919b6000c0ab406b84c247441df8ee72cd5019641d8b06803b006402880f101ea007477d8333066e1d44052807100d5007607a801900a203c49a7937d0446487c0aa8d8d0d86098c52d810301e600740328409252e05c41dd80d70536122a081c0511b1a053207ac05102b6040c97b86bb029903a6028807302de0292067c3d9003d02aea2a932a813b001c039408997060e6c5a3408595020292022c0f1008a05b4093810b264100660bb801880ff066c0c281b080ef2434091406580ee07e200cc0090d120194078808900fe0064042803f00ee037c08983bb02da04f4086825d043502160788051022204b4038c0fb03f1006604480650d12007c0388b13025a3824a0780b7003e006404285f91e6d01c6344806502f201c2044c68900ca05c43448065011205e46d380f1003e2fcc2f7809d007e053c1dd807302420dc40bf409d813a007a044c0650d12007c589817117e6180c044809d8032052a044c68900ca05c403ec61500021862032c01f00ca4fac5fa86bf00f901a63c6806880cb0194038cda70b960212034c2332759019603f803b00ca00941db801900d2420c8338089294a033c03840899c12007c589940f131d01960328bf3003e0064459808597da0e5c62540658c6a001403240838322378a03ec90d00aa34da02bc0dd0f6900e60b48614803f00e400f8088807303a456887851b962bbc02b801f167e01f448188b100722c140418085157d020e1ab80830ebd021602b80c88073372c577803900ae021455f801b06ea4cf45688dcb15de01f44829247003e2cfc07680512c3e2ce407a80aa810b2b446e58aef00ae01f448188b1108e007c59f80ed00a203a417f876106ae5ce497e808316662cac34087a516722c5407a81370156085c0428a5302c60eb4557407d81da03a43c287c7155e169c57e87c51641015e6e58aef0f822b4403e80e9003e2cfc04e813b157e015c3e3922f155e07cc4c492fd1532523c5994057957e240c45880568277372c577809d003e2cfc1ba80e915a21e14182933d25fa0eb4b5785c9166502ee028810b0275005e05d8016801b003400b41198232005a081c103002d05fe10180168087010c00b415982b2005a00dc01b002d05ee0e080168133026400b40c98192005a042c085002d05e6ba0801680ef01dc00b41438286005a0b9cd95002d05c613e80168107020c00b416f8a12005a028c051002d05b6596801680f301e400b416badf6005a047c08f002d05a6247801682cf3ab400b416596f6005a0b1ce0f002d05766e8801682af389400b4155a6b6005a0a7d6c5002d02060408016829b57ac00b4149ad9e005a0a3c70d16b9050624a8016827b0f9400b413b8d4a005a09cd709002d04de3698016826b48b400b412dade6005a095d6a7002d049eb1d8016824b53bc00b4121a56e005a08ed2bb002d044e70a80168223472c00b410d8dfa005a085c6fb002d03ee37c801681eb1bdc00b40f18db2005a076c6d7002d039e36a801681ab0b8c00b40d389c2005a068c4e9002d02ae3908016814b1c9400b40a381462ec42fd8aae814700dc5e6408d87da355201bc037014604341da808d01aa04341da87d70c22028e08683b50a96035401f87d6812f0efc00987b0811b4ba4b63408b8f821562044cb6301d1020e02896fe81031b5c493407381020f3a01bc3b5012d005e2828073000201cc00b85a3277a) (ReplayFast.packedGroup 6 0x4c01d8029003e00bc31980011d8600fc00f802f000a002c00380192826186c0048083032206947f7908121063b4c023814501c210c4013890d01de0efc833823d0092144402680db0252287402d40499d0604a43fc403f803e00bc3198056807700a4009863d007618e2014c013003e00a431a8007006500a600f8013005218ec02e802e8053004c3188ee7001d004e0098037005205dc01f92f702b63b0a01fc013006e00fc0148177000a002c00f801900d6012c6ea87110091012e0098029000a1efc1f1890d15a901260148013006e006401f806b003e05dc0028ee8807f004c01b801903a200a401f803702ed00fe084803e8027007c014800700260de201fc01f01be013c67540299dce03e2009c0290026022c00c40358c26003a009c02900e61f04014803506d201548da8012805300d40ad800501ba027400f937d184e001c00c8049077600fc014929100a500a608f802907d2089c06693c30f1e4f84357821e8093056c8e787bf0f1a01a446f403f803e001c00c803502b64bdc1f1809d01ba00141dd80bf02ee003c309807d277a4a4420c95ec806b007c01a800701ba00fc00c833703a21d2c74c8096806b567c65f803717ea007c00a83872b8a1f04502861300321f049db890d006900fe00f800702ee003c19a8b1a806b007c0388c7d0063163c08b402f8d7e00d2016c007003d00ae00a801e80370ecc00a4013820a007a003c015077e001c00180130036259401595b324f61fb400a83bf00362594015927b000e000cad98009006e23dc0f485fb033d00ae009800e80370054009800f000e000c0158063005a006c056402b802a0efc01683b3288a002c009802f001e021ca758007000600ec02491e901460b446dd8b53039200aa017c03f02b6309c00a8013000e000c0168037001e4df4b0b943f25ee03fc108800f2c2e4814017809b2446000c005800900be19640738030807f00541d983bf006e01d400980070006003c9be9617041d004e0038003002656cc00a83bf005a00fc00480cb12aa336c32c403f802a001c016804b007e006e00d80a48097005401686350149004e00a802d00c218d40528061000207940098007000600540eb802d076600dc00580091d86012c19481a503220e449a88ed280c3005400383bf005a00fc18289550722309c0ad92f70a4a059a009c015000e0efc4b280c7002a0efc4b280070006075c01683b3006e004c0058009009723dc45180890dca0644168804a8027004c00a83bf12ca00b43e0806102ce0e443a1874b0eae019451d853480cb0054016803700fa04749614061802a0efc4b2813f000f00541df80070f6a390c009859d283a506c7614007800e00541df803b0f69012e8ba8b52800f0054016800703f649ec1c4804a800f487c9be9623002a0efc01683b3006e018403a8213041e1da40038837063a2cbc3d84061802a0efc93d806500a7004c3da404b8356555c763401580a6027400a83ca8043549c9db401580a6008400a803700a253e402593c123a24d5caf2826d014e1454030404b80a20054025806700de4d7418680df236a167a037c1472bce397a033c01500964efc037405380420054029800501be4cb409980b50baa5792029c0530796012c079808480a7008406083ca8043014c01080150002019c00295e500f501beaf38e3a80cf019c9ab806e80cf005402580672b6200240d28ef880cf07941e54053802a012c04a82cf000a0b7c17495b12e62027a010c02101260052010c01500961f04010890d12321c3a010c053002b012c0108ceb00ce1f04486801500fe2f9a033c7c100ed008601080a10e5e012ca09858080434e8c02580370f82003c033803f00fa184c3c880a90b02567c39780210cce0232054c00f007e1e445278334814f4cb494381470789027606e80de8097007c04e803700950286000800e813b027416f800527820e7406f9227073a579c08093b6813b0e7404ad3c100dd024e0d680b48097012c5e683ab186d022e1b4807280a7021c02940658f821e440e8830512a6248c05080a92b89017602e863500ca369401686e30159017631a8da50c6a00245c9805d1601019631a8da50c6a57cc032407b8d7a007a036d3b700cb007c397899680bb138c56e89d500b3000cad84053812a34a47b781c92059012e1d883af172100d63ee8104806705dc0074023806e008a012cb9b181d008e01280fb0f7e05dc00787cf004618d400b4023803205dc011807317ea0c9c0ff40238c820344069814127d5003e0458023003200d4035801f0066014c0df81c3001e3cac004890d031a3b1201ac033003e014c0e281bf001e00d4486902d0e5e33e201ac033003e014c0e280588047022c02581e50066007c02981c50386008c8c3803500ca1cbc0498f1326a2061a01ac023011600cc00f8053038a06fc01a902c8047022c02581e503c6007c0198053037e070c00780230e5e3cac02e87430e960c1451c402381160efc002809d0096319c0f2803b003e00cc02981bf0386003c4aa80231e56243402e942300f5008e04583bf000a02749b480232ae60542029c0530e5e38ca029c009003e014c019818d001e24347834033a10e007c019806d14d241da036c01f006601b483b80af210d01b6019808b006a00640e8800f0e5e001402581e50076038c9b493710046)) (q (ReplayFast.packedGroup 4 0x4640af863b00ba1902001c0030002001c02883cf01924edc0ac970b00b1000e000803300ba001c00b4001800e000c00580e9001e0024005966b000e000c01180010c6a05b41dd80d70fdd000e07c8005000e002407c80032cd60072001c00d01f2001c00480f10006043406a81550102062a006c011001a25ca008c7c101f20024003801c801b1f0400c875101f200240018001000e03546f78efb066d0026008800f003e000c00593af0002001c07c94152ae603b404880990012036ca5883af0fde001c1dd813902921852005c001003200b45fa4005805a0062001c0f9000a000c00840058d76001c0b9400381d64d42000c00b0006309c00380230006056c005800f000a188c000800d01761862006c007001e000407581430165000e00580070026003c0008043004a000c013800700a2057432080c90082003405840278e5e007c0058013000654f41dc8007004a008c0b580a48007001c021800301d20062012c175001d004e0098035000e003c2f5808e8027002c3df801f0e5e06a2005c007001604ac00780250026056c0028cbd25ee05740924025800e008c03e4013801e001c04785eb0c21002e4b9800f00021cbc00f800b1d8a063c7f7400b804a04a463b85d119e1001e0038da50016212456e80078016007c00381768017) (q (ReplayFast.packedGroup 2 0xac0648389137e007c001807300a202b400d932d00124edcb1e807901010026001800718c6045c5f7803d0112065426c8f4102ca02dc4524005800e000401580c9003e243c056801b0041000e000800301fe001400489d5267201b2004c01f002a00160008007000a00cc0b5805d014900160018001000e) (ReplayFast.packedGroup 1 0x8005006e000a002c02d000305dc0004003800a001c0788001005603241c489bf003e000c0398051015a011499680390061001600280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31804 : (runProg 6 (evenMask 217) (s31804,get4 s31804 0) p31804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h62 h64 h78 h79 h91 h94 h96 h109 h116 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31804 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R (R Z7214 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z887,(R (R Z4581 u62 62) u126 126),Z887,Z887⟩,⟨Z1765,(R (R Z5415 u62 62) u126 126),Z1765,Z1765⟩,⟨Z2420,(R (R Z6348 u64 64) u128 128),Z2420,Z2420⟩⟩,⟨⟨(R u68 Z172 68),Z3691,(R (R Z7387 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1105,Z4727,Z1105,Z1105⟩,⟨Z1986,Z5695,Z1986,Z1986⟩,⟨Z2668,(R (R Z6652 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3882,Z7712,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5012 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),(R (R Z5812 u62 62) u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2844 117),Z6871,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4334 u91 91),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1472,Z5204,Z1472,Z1472⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨(R u57 Z3010 57),(R (R Z7035 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨Z942,(R (R Z4616 u62 62) u126 126),Z942,Z942⟩,⟨Z1818,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1818,Z1818⟩,⟨(R u46 Z2458 46),Z6422,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u14 Z242 14),Z3735,Z7476,(R u14 Z242 14)⟩,⟨Z1146,(R Z4927 u79 79),Z1146,Z1146⟩,⟨Z2021,(R (R Z5723 u62 62) u126 126),Z2021,Z2021⟩,⟨(R u53 Z2729 53),Z6716,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4080 u79 79),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z491 u78 78)⟩,⟨Z1312,(R (R (R (R Z5034 u62 62) u79 79) u109 109) u126 126),Z1312,Z1312⟩,⟨Z2160,(R (R (R Z5837 u62 62) u109 109) u126 126),Z2160,Z2160⟩,⟨(R Z2908 u116 116),Z6905,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4388,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1565,(R (R Z5256 u62 62) u126 126),Z1565,Z1565⟩,⟨Z2273,(R Z6162 u116 116),Z2273,Z2273⟩,⟨(R Z3073 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7294,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4666 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z5552,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6494 u94 94),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z323,Z3783,(R (R Z7538 u64 64) u128 128),Z323⟩,⟨Z1175,(R Z4951 u79 79),Z1175,Z1175⟩,⟨Z2044,Z5756,Z2044,Z2044⟩,⟨(R u117 Z2749 117),Z6755,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4182 u62 62) u126 126),(R (R Z7802 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1346,(R Z5055 u79 79),Z1346,Z1346⟩,⟨Z2194,Z5865,Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z6943,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z719,Z4504,Z719,Z719⟩,⟨(R u96 Z1640 96),Z5303,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2294,(R (R Z6230 u64 64) u128 128),Z2294,Z2294⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7122,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R (R Z7342 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z4694,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z5656,Z1951,Z1951⟩,⟨(R Z2608 u116 116),Z6578,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R Z7643 u94 94),(R u4 Z353 4)⟩,⟨Z1211,(R Z4975 u79 79),Z1211,Z1211⟩,⟨Z2070,Z5783,Z2070,Z2070⟩,⟨Z2806,(R (R Z6805 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4246 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R Z5146 u62 62) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u57 Z2950 57),(R Z6992 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4545 u62 62) u126 126),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1706,(R (R Z5371 u62 62) u126 126),Z1706,Z1706⟩,⟨Z2404,(R (R Z6290 u64 64) u128 128),Z2404,Z2404⟩,⟨Z3331,Z7173,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,Z7222,(R u1 Z13 1)⟩,⟨Z903,Z4586,Z903,Z903⟩,⟨Z1788,(R Z5428 u91 91),Z1788,Z1788⟩,⟨Z2432,Z6366,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z186 1),Z3716,(R (R (R Z7397 u64 64) u116 116) u128 128),(R u1 Z186 1)⟩,⟨Z1118,(R (R Z4732 u62 62) u126 126),Z1118,Z1118⟩,⟨Z2001,Z5699,Z2001,Z2001⟩,⟨Z2673,(R (R Z6670 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R (R Z7722 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5021 u79 79) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z5818 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2848 117),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4350 u91 91),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1487,(R Z5211 u91 91),Z1487,Z1487⟩,⟨Z2250,Z6102,Z2250,Z2250⟩,⟨(R u57 Z3014 57),Z7042,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z7262,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z4636 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5500 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u46 Z2467 46),(R Z6442 u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z264,Z3741,(R (R Z7487 u64 64) u128 128),Z264⟩,⟨Z1154,(R Z4932 u79 79),Z1154,Z1154⟩,⟨Z2026,(R (R (R Z5730 u62 62) u109 109) u126 126),Z2026,Z2026⟩,⟨(R u53 Z2736 53),Z6732,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z512,(R Z4100 u79 79),(R (R (R Z7767 u64 64) u94 94) u128 128),Z512⟩,⟨Z1322,(R Z5038 u79 79),Z1322,Z1322⟩,⟨Z2176,Z5843,Z2176,Z2176⟩,⟨(R u57 Z2914 57),Z6914,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z707,Z4408,Z707,Z707⟩,⟨Z1569,(R (R Z5275 u62 62) u126 126),Z1569,Z1569⟩,⟨Z2279,Z6178,Z2279,Z2279⟩,⟨Z3088,Z7079,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,Z7301,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4674,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5563 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6522,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z332 u79 79),Z3789,(R Z7578 u94 94),(R Z332 u79 79)⟩,⟨Z1179,(R (R Z4959 u79 79) u91 91),Z1179,Z1179⟩,⟨Z2052,(R Z5763 u109 109),Z2052,Z2052⟩,⟨(R u53 Z2754 53),Z6766,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4200,(R (R Z7816 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1358,(R Z5073 u91 91),Z1358,Z1358⟩,⟨Z2204,(R (R Z5869 u62 62) u126 126),Z2204,Z2204⟩,⟨(R u121 Z2937 121),(R Z6957 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z723,Z4510,Z723,Z723⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5310 u62 62) u126 126),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u46 Z2350 46),Z6242,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3234 u64 64),(R Z7134 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,(R Z7353 u94 94),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z4701 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z5663,Z1963,Z1963⟩,⟨Z2613,(R Z6594 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z367 68),Z3841,(R (R Z7666 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),(R Z4991 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2076,(R (R Z5788 u62 62) u126 126),Z2076,Z2076⟩,⟨(R u53 Z2810 53),Z6820,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z599,Z4300,Z599,Z599⟩,⟨(R u96 Z1433 96),(R (R (R Z5170 u62 62) u109 109) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R u121 Z2974 121),Z7002,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨Z1734,(R Z5392 u109 109),Z1734,Z1734⟩,⟨Z2408,Z6302,Z2408,Z2408⟩,⟨Z3351,Z7182,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R (R Z7237 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z913,Z4596,Z913,Z913⟩,⟨Z1797,(R Z5457 u91 91),Z1797,Z1797⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6394 u116 116),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z208 65),Z3722,(R Z7444 u94 94),(R u65 Z208 65)⟩,⟨Z1125,(R Z4909 u79 79),Z1125,Z1125⟩,⟨Z2007,(R (R Z5705 u62 62) u126 126),Z2007,Z2007⟩,⟨Z2681,(R (R Z6686 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z459 14),Z3954,(R Z7735 u94 94),(R u14 Z459 14)⟩,⟨Z1288,(R Z5025 u79 79),Z1288,Z1288⟩,⟨Z2136,(R Z5823 u109 109),Z2136,Z2136⟩,⟨Z2878,Z6888,Z2878,Z2878⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1498 u94 94),(R (R (R Z5220 u62 62) u91 91) u126 126),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2264,Z6118,Z2264,Z2264⟩,⟨(R u121 Z3028 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨Z35,Z3539,Z7275,Z35⟩,⟨(R u4 Z976 4),(R (R (R Z4642 u62 62) u109 109) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z5505 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2485,Z6462,Z2485,Z2485⟩⟩,⟨⟨(R Z279 u78 78),Z3757,(R Z7499 u116 116),(R Z279 u78 78)⟩,⟨Z1160,(R Z4936 u79 79),Z1160,Z1160⟩,⟨Z2030,(R (R Z5736 u62 62) u126 126),Z2030,Z2030⟩,⟨(R u117 Z2740 117),(R Z6738 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,(R (R (R Z4113 u62 62) u79 79) u126 126),(R Z7785 u116 116),Z523⟩,⟨Z1334,(R Z5044 u79 79),Z1334,Z1334⟩,⟨(R Z2183 u110 110),(R (R Z5855 u62 62) u126 126),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2921 57),Z6920,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z711,Z4418,Z711,Z711⟩,⟨Z1573,(R (R (R Z5290 u62 62) u109 109) u126 126),Z1573,Z1573⟩,⟨Z2284,(R Z6194 u94 94),Z2284,Z2284⟩,⟨(R Z3101 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3589,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4682,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R Z5575 u62 62) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2576,(R Z6534 u94 94),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z339 4)⟩,⟨Z1186,(R (R (R (R Z4964 u62 62) u79 79) u91 91) u126 126),Z1186,Z1186⟩,⟨Z2060,Z5775,Z2060,Z2060⟩,⟨(R u53 Z2760 53),(R Z6777 u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4220,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u4 Z566 4)⟩,⟨Z1367,(R Z5088 u91 91),Z1367,Z1367⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z6973,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z729,(R Z4524 u109 109),Z729,Z729⟩,⟨Z1659,(R Z5317 u91 91),Z1659,Z1659⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6258,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3257,(R (R Z7151 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,Z7364,(R u68 Z164 68)⟩,⟨Z1087,(R (R Z4713 u62 62) u126 126),Z1087,Z1087⟩,⟨(R Z1972 u110 110),(R (R Z5670 u62 62) u126 126),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2639,(R Z6622 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z377 68),Z3860,(R (R Z7686 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1221,(R Z5003 u79 79),Z1221,Z1221⟩,⟨Z2080,(R (R (R Z5794 u62 62) u109 109) u126 126),Z2080,Z2080⟩,⟨(R u53 Z2820 53),(R Z6839 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z615,Z4309,Z615,Z615⟩,⟨(R u96 Z1439 96),Z5186,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2235,Z6034,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7009,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4562,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5403,Z1749,Z1749⟩,⟨Z2412,Z6318,Z2412,Z2412⟩,⟨Z3357,(R Z7192 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R Z7248 u94 94),(R u65 Z23 65)⟩,⟨Z935,Z4604,Z935,Z935⟩,⟨Z1814,(R Z5478 u91 91),Z1814,Z1814⟩,⟨(R (R Z2453 u79 79) u109 109),Z6406,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z218 65),Z3727,Z7456,(R u65 Z218 65)⟩,⟨Z1129,(R (R (R Z4919 u62 62) u79 79) u126 126),Z1129,Z1129⟩,⟨Z2011,(R Z5717 u109 109),Z2011,Z2011⟩,⟨(R u53 Z2724 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z476,(R Z4054 u79 79),(R (R (R Z7740 u64 64) u94 94) u128 128),Z476⟩,⟨Z1302,(R (R Z5029 u79 79) u109 109),Z1302,Z1302⟩,⟨(R u46 Z2147 46),(R (R (R Z5833 u62 62) u109 109) u126 126),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2895,(R (R Z6900 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z666 14),(R Z4368 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1508 14),(R (R Z5233 u62 62) u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2269,Z6142,Z2269,Z2269⟩,⟨(R Z3050 u91 91),(R Z7058 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3545,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),Z4651,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R (R Z5530 u62 62) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6486 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z302,Z3776,(R (R Z7521 u64 64) u128 128),Z302⟩,⟨Z1165,(R Z4945 u79 79),Z1165,Z1165⟩,⟨Z2036,(R (R Z5750 u62 62) u126 126),Z2036,Z2036⟩,⟨(R u117 Z2744 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4126,(R (R Z7795 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1338,(R (R (R Z5049 u62 62) u79 79) u126 126),Z1338,Z1338⟩,⟨(R Z2187 u110 110),(R (R Z5860 u62 62) u126 126),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z715,Z4492,Z715,Z715⟩,⟨Z1594,Z5298,Z1594,Z1594⟩,⟨Z2290,Z6214,Z2290,Z2290⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7109,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3595,Z7329,(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R (R Z4686 u62 62) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1935 46),Z5583,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2584,(R (R Z6562 u94 94) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R (R Z7622 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R Z4970 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2065,Z5779,Z2065,Z2065⟩,⟨(R u117 Z2783 117),Z6790,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4237,(R (R Z7847 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1403,Z5114,Z1403,Z1403⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z6986,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z762 14),Z4538,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1692 65),(R (R Z5338 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6274,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R Z3261 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3684,(R (R Z7376 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1098,(R (R Z4722 u62 62) u126 126),Z1098,Z1098⟩,⟨(R Z1976 u110 110),(R (R (R Z5685 u62 62) u109 109) u126 126),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2661 u116 116),Z6634,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R Z7691 u94 94),(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),(R Z5008 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),Z5801,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4324 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1452,Z5191,Z1452,Z1452⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z7019,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z864,Z4572,Z864,Z864⟩,⟨Z1760,Z5408,Z1760,Z1760⟩,⟨Z2416,Z6338,Z2416,Z2416⟩,⟨Z3385,Z7199,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7217 u94 94),(R u1 Z9 1)⟩,⟨Z895,(R (R Z4582 u62 62) u126 126),Z895,Z895⟩,⟨Z1771,(R (R Z5417 u62 62) u126 126),Z1771,Z1771⟩,⟨Z2421,Z6350,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z173 68),Z3692,(R (R Z7391 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1108,Z4728,Z1108,Z1108⟩,⟨Z1990,(R (R Z5696 u62 62) u126 126),Z1990,Z1990⟩,⟨Z2669,Z6654,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z3883,Z7715,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5013 u79 79) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5813,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4336 u91 91),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1473,(R (R Z5206 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2245,(R Z6094 u116 116),Z2245,Z2245⟩,⟨(R u57 Z3011 57),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7258,(R u65 Z28 65)⟩,⟨(R Z964 u91 91),Z4618,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5493 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,Z6426,Z2459,Z2459⟩⟩,⟨⟨(R u14 Z243 14),Z3737,(R (R Z7478 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1150,(R (R Z4929 u79 79) u109 109),Z1150,Z1150⟩,⟨Z2023,Z5724,Z2023,Z2023⟩,⟨(R u53 Z2731 53),Z6718,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4082 u79 79),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z492 u78 78)⟩,⟨Z1313,(R (R Z5035 u79 79) u109 109),Z1313,Z1313⟩,⟨Z2164,Z5838,Z2164,Z2164⟩,⟨(R Z2909 u128 128),(R Z6907 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4390 u109 109),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1566,Z5261,Z1566,Z1566⟩,⟨Z2274,(R (R Z6166 u64 64) u128 128),Z2274,Z2274⟩,⟨(R Z3074 u64 64),Z7070,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3570,Z7295,Z88⟩,⟨(R u68 Z999 68),(R (R Z4667 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R (R Z5557 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6498,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3784,(R (R Z7565 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1176,(R (R Z4952 u79 79) u91 91),Z1176,Z1176⟩,⟨Z2045,Z5757,Z2045,Z2045⟩,⟨(R u117 Z2750 117),Z6759,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4184 u62 62) u126 126),Z7805,(R u4 Z554 4)⟩,⟨Z1347,(R (R (R Z5056 u62 62) u79 79) u126 126),Z1347,Z1347⟩,⟨Z2196,(R (R Z5866 u62 62) u126 126),Z2196,Z2196⟩,⟨(R u121 Z2934 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z720,(R (R Z4505 u62 62) u126 126),Z720,Z720⟩,⟨(R u96 Z1649 96),Z5304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 Z2299 46),Z6234,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3211,(R (R Z7127 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R Z7343 u94 94),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4696,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R Z2609 u116 116),Z6582,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z361 68)⟩,⟨Z1212,(R Z4976 u79 79),Z1212,Z1212⟩,⟨Z2071,(R (R Z5784 u62 62) u126 126),Z2071,Z2071⟩,⟨(R u53 Z2807 53),(R Z6808 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4248 u62 62) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R (R Z5155 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R u57 Z2954 57),(R Z6998 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4546 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1712,(R (R Z5380 u62 62) u126 126),Z1712,Z1712⟩,⟨Z2405,(R (R Z6292 u64 64) u128 128),Z2405,Z2405⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,Z7224,(R u1 Z14 1)⟩,⟨Z905,Z4588,Z905,Z905⟩,⟨Z1789,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1789,Z1789⟩,⟨Z2433,Z6374,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z202 65),Z3718,(R (R Z7422 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1121,(R Z4904 u79 79),Z1121,Z1121⟩,⟨Z2003,Z5701,Z2003,Z2003⟩,⟨Z2675,Z6678,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z430 65),(R Z3914 u91 91),(R (R Z7726 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5022 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z5819 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4352 u91 91),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R Z1495 u94 94),(R (R Z5214 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2252,Z6106,Z2252,Z2252⟩,⟨(R u57 Z3015 57),Z7044,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z7263 u116 116),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z4637 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u46 Z2469 46),(R (R Z6446 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z270,Z3753,(R (R (R Z7488 u64 64) u116 116) u128 128),Z270⟩,⟨Z1155,(R Z4933 u79 79),Z1155,Z1155⟩,⟨Z2027,(R Z5731 u109 109),Z2027,Z2027⟩,⟨(R u117 Z2737 117),Z6733,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z514,(R Z4104 u79 79),(R (R (R (R Z7768 u64 64) u94 94) u116 116) u128 128),Z514⟩,⟨Z1328,(R (R (R Z5040 u62 62) u79 79) u126 126),Z1328,Z1328⟩,⟨Z2177,(R (R Z5848 u62 62) u126 126),Z2177,Z2177⟩,⟨(R u57 Z2917 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z708,(R (R Z4413 u62 62) u126 126),Z708,Z708⟩,⟨Z1570,(R (R Z5283 u62 62) u126 126),Z1570,Z1570⟩,⟨Z2280,Z6182,Z2280,Z2280⟩,⟨Z3094,(R (R Z7081 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,Z7302,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4676,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z5564 u62 62) u109 109) u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6529 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z333 u79 79),Z3791,Z7582,(R Z333 u79 79)⟩,⟨Z1180,(R (R Z4960 u79 79) u91 91),Z1180,Z1180⟩,⟨Z2056,(R (R (R Z5766 u62 62) u109 109) u126 126),Z2056,Z2056⟩,⟨(R u53 Z2756 53),(R Z6769 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4206,(R (R Z7822 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1363,Z5074,Z1363,Z1363⟩,⟨Z2207,Z5870,Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5311,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6246,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R Z3235 u64 64),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z7359 u94 94),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4702 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5666,Z1966,Z1966⟩,⟨Z2623,(R (R Z6600 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z371 68),Z3854,(R (R Z7672 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),(R Z4993 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2077,(R Z5789 u109 109),Z2077,Z2077⟩,⟨(R u53 Z2817 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z602 14),Z4303,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1435,(R (R Z5176 u62 62) u126 126),Z1435,Z1435⟩,⟨Z2232,(R Z6022 u116 116),Z2232,Z2232⟩,⟨(R u121 Z2975 121),Z7006,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4554,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z5393 u109 109),Z1736,Z1736⟩,⟨Z2409,Z6306,Z2409,Z2409⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7238 u94 94),(R u65 Z20 65)⟩,⟨Z914,Z4598,Z914,Z914⟩,⟨Z1799,(R (R (R Z5462 u62 62) u91 91) u126 126),Z1799,Z1799⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6398 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z212 65),Z3724,(R Z7450 u94 94),(R u65 Z212 65)⟩,⟨(R Z1126 u94 94),(R Z4910 u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2008,Z5706,Z2008,Z2008⟩,⟨Z2684,(R (R Z6688 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z464,Z3958,(R Z7736 u94 94),Z464⟩,⟨Z1290,(R Z5026 u79 79),Z1290,Z1290⟩,⟨Z2138,(R (R (R Z5826 u62 62) u109 109) u126 126),Z2138,Z2138⟩,⟨(R Z2880 u64 64),Z6892,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1499,(R Z5221 u91 91),Z1499,Z1499⟩,⟨Z2266,Z6122,Z2266,Z2266⟩,⟨(R u121 Z3036 121),Z7053,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R Z7276 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4643 u62 62) u109 109) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5506 u62 62) u91 91) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2487,Z6466,Z2487,Z2487⟩⟩,⟨⟨(R Z280 u78 78),Z3762,(R (R Z7511 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1161,(R (R Z4937 u79 79) u91 91),Z1161,Z1161⟩,⟨Z2032,Z5737,Z2032,Z2032⟩,⟨(R u117 Z2741 117),Z6739,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4114 u62 62) u79 79) u126 126),(R (R Z7786 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1335 u94 94),(R (R (R Z5045 u62 62) u79 79) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2184 u110 110),Z5856,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2922 57),(R Z6922 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z712,Z4472,Z712,Z712⟩,⟨(R u96 Z1581 96),Z5294,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2285,Z6200,Z2285,Z2285⟩,⟨(R Z3102 u116 116),Z7096,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3591,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4683,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z5576,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2581,(R Z6542 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u4 Z340 4),Z3809,Z7598,(R u4 Z340 4)⟩,⟨Z1189,(R (R Z4965 u79 79) u91 91),Z1189,Z1189⟩,⟨Z2061,Z5776,Z2061,Z2061⟩,⟨(R u53 Z2763 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4230,(R (R Z7836 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1394,(R (R (R Z5100 u62 62) u91 91) u126 126),Z1394,Z1394⟩,⟨Z2215,Z5958,Z2215,Z2215⟩,⟨(R u121 Z2942 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z730,Z4530,Z730,Z730⟩,⟨(R u1 Z1663 1),Z5330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2359 46),Z6260,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3258 u128 128),Z7155,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,Z7365,(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4714 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1973,Z5673,Z1973,Z1973⟩,⟨Z2658,(R (R Z6626 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R (R (R Z7687 u64 64) u116 116) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R (R Z5004 u79 79) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2081,(R Z5795 u109 109),Z2081,Z2081⟩,⟨(R u53 Z2821 53),(R Z6845 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4310,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1444 u91 91),(R (R Z5188 u62 62) u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R u121 Z2982 121),Z7010,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5404,Z1750,Z1750⟩,⟨Z2413,Z6322,Z2413,Z2413⟩,⟨Z3359,Z7193,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7250 u94 94),(R u65 Z24 65)⟩,⟨Z938,Z4608,Z938,Z938⟩,⟨Z1815,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1815,Z1815⟩,⟨Z2454,(R Z6410 u94 94),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z7458,(R u65 Z219 65)⟩,⟨Z1134,(R Z4921 u79 79),Z1134,Z1134⟩,⟨Z2012,Z5718,Z2012,Z2012⟩,⟨(R u53 Z2725 53),(R (R (R Z6710 u64 64) u116 116) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z482,(R (R Z4062 u79 79) u91 91),(R (R (R Z7747 u64 64) u94 94) u128 128),Z482⟩,⟨Z1305,(R (R Z5030 u79 79) u109 109),Z1305,Z1305⟩,⟨(R u46 Z2149 46),(R Z5834 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2901,Z6901,Z2901,Z2901⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4378,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u14 Z1517 14),Z5234,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2270,Z6146,Z2270,Z2270⟩,⟨Z3052,Z7059,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3548,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4652,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5535,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6490 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z303,Z3778,(R Z7522 u94 94),Z303⟩,⟨Z1169,(R Z4947 u79 79),Z1169,Z1169⟩,⟨Z2038,(R (R Z5752 u62 62) u126 126),Z2038,Z2038⟩,⟨(R u117 Z2745 117),Z6748,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4132 u91 91),(R (R (R Z7796 u64 64) u116 116) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1339 u94 94),(R (R (R Z5052 u62 62) u79 79) u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2188 u110 110),Z5861,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2930 121),Z6933,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z716,Z4494,Z716,Z716⟩,⟨(R (R Z1605 u79 79) u91 91),Z5299,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2291,Z6222,Z2291,Z2291⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3596,(R (R Z7331 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),(R (R Z4688 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1937,(R (R Z5584 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2585,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R (R Z7631 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R (R Z4971 u79 79) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,Z5780,Z2066,Z2066⟩,⟨(R u117 Z2785 117),(R Z6791 u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4239,(R (R (R Z7848 u64 64) u116 116) u128 128),(R u68 Z583 68)⟩,⟨Z1404,(R (R Z5136 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨Z765,Z4540,Z765,Z765⟩,⟨(R u65 Z1694 65),Z5339,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z6282,Z2401,Z2401⟩,⟨Z3263,(R (R Z7166 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3686,Z7380,(R u68 Z169 68)⟩,⟨Z1099,(R (R Z4723 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1977,(R (R Z5691 u62 62) u126 126),Z1977,Z1977⟩,⟨(R Z2662 u116 116),Z6642,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),(R Z5009 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),Z5802,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2835 117),Z6860,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4326 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1469,(R (R Z5192 u62 62) u126 126),Z1469,Z1469⟩,⟨Z2240,(R Z6062 u94 94),Z2240,Z2240⟩,⟨(R u57 Z3001 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z877,Z4578,Z877,Z877⟩,⟨Z1761,Z5411,Z1761,Z1761⟩,⟨Z2417,Z6340,Z2417,Z2417⟩,⟨Z3386,(R (R Z7201 u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3420,Z7218,(R u1 Z11 1)⟩,⟨Z899,(R (R Z4583 u62 62) u126 126),Z899,Z899⟩,⟨Z1782,(R (R Z5423 u91 91) u109 109),Z1782,Z1782⟩,⟨Z2423,Z6358,Z2423,Z2423⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7395 u116 116),(R u68 Z174 68)⟩,⟨Z1114,(R (R Z4729 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1995,Z5697,Z1995,Z1995⟩,⟨Z2670,Z6662,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R (R Z7717 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5019 u62 62) u79 79) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),(R (R Z5814 u62 62) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4338 u91 91) u109 109),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1484,Z5207,Z1484,Z1484⟩,⟨Z2247,(R (R Z6098 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u57 Z3012 57),Z7038,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7259,(R u65 Z29 65)⟩,⟨Z966,Z4620,Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5496 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2461,Z6430,Z2461,Z2461⟩⟩,⟨⟨(R u14 Z248 14),Z3738,Z7480,(R u14 Z248 14)⟩,⟨Z1151,(R Z4930 u79 79),Z1151,Z1151⟩,⟨Z2024,(R Z5725 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2732 53),Z6722,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z493,(R Z4088 u79 79),(R Z7760 u94 94),Z493⟩,⟨Z1316,(R Z5036 u79 79),Z1316,Z1316⟩,⟨Z2166,Z5839,Z2166,Z2166⟩,⟨(R (R Z2910 u116 116) u128 128),Z6908,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4392 u109 109),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1567,(R (R Z5266 u62 62) u126 126),Z1567,Z1567⟩,⟨Z2276,Z6170,Z2276,Z2276⟩,⟨(R Z3075 u64 64),(R Z7072 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3574,(R Z7297 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4668 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5559 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z329 u79 79),Z3786,(R (R (R Z7566 u64 64) u116 116) u128 128),(R Z329 u79 79)⟩,⟨Z1177,(R (R Z4957 u79 79) u91 91),Z1177,Z1177⟩,⟨Z2047,Z5758,Z2047,Z2047⟩,⟨(R u117 Z2751 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4186,(R (R Z7807 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨Z2198,Z5867,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z6946,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z721,(R (R Z4506 u62 62) u126 126),Z721,Z721⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5305 u62 62) u126 126),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z7128 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,Z7350,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z4698,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨(R Z2610 u116 116),Z6590,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3839,Z7657,(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z4977 u62 62) u79 79) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,(R (R Z5786 u62 62) u126 126),Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z6809,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4252,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),(R (R Z5163 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u57 Z2955 57),(R (R Z6999 u94 94) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4548 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1726,Z5386,Z1726,Z1726⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨Z3339,(R Z7178 u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R (R Z7226 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z908,(R Z4590 u109 109),Z908,Z908⟩,⟨Z1790,(R Z5430 u91 91),Z1790,Z1790⟩,⟨Z2435,Z6378,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z206 65),Z3719,(R (R Z7433 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),(R Z4905 u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2004,Z5702,Z2004,Z2004⟩,⟨Z2677,(R Z6682 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z431 65),Z3930,(R (R Z7731 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5023 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R (R (R Z5821 u62 62) u109 109) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z6885,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z660 14),(R Z4356 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1496 u94 94),(R Z5215 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2254,Z6110,Z2254,Z2254⟩,⟨(R u121 Z3026 121),Z7048,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R (R Z7264 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R Z4638 u109 109),Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z5502 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2472,(R (R Z6448 u64 64) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R Z275 u78 78),Z3754,(R Z7491 u94 94),(R Z275 u78 78)⟩,⟨Z1156,(R Z4934 u79 79),Z1156,Z1156⟩,⟨Z2028,Z5733,Z2028,Z2028⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z515,(R Z4108 u79 79),(R Z7780 u116 116),Z515⟩,⟨Z1329,(R Z5041 u79 79),Z1329,Z1329⟩,⟨Z2178,(R (R Z5850 u62 62) u126 126),Z2178,Z2178⟩,⟨(R u57 Z2918 57),Z6917,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z709,(R (R Z4414 u62 62) u126 126),Z709,Z709⟩,⟨Z1571,(R Z5285 u109 109),Z1571,Z1571⟩,⟨Z2281,Z6186,Z2281,Z2281⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7085 u94 94),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,Z7304,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4678,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z5570 u62 62) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z3797,(R (R Z7587 u64 64) u128 128),Z334⟩,⟨Z1181,(R (R Z4961 u79 79) u91 91),Z1181,Z1181⟩,⟨Z2058,(R (R Z5772 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u53 Z2757 53),Z6770,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4210,(R (R Z7826 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1364,(R (R Z5086 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2210,(R (R Z5871 u62 62) u126 126),Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z6962,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,Z4520,Z725,Z725⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5312 u62 62) u126 126),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u46 Z2353 46),Z6250,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3237,Z7142,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z4704 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z5667,Z1969,Z1969⟩,⟨Z2634,Z6602,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z372 68),Z3858,(R (R Z7677 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1218,(R Z4995 u79 79),Z1218,Z1218⟩,⟨Z2078,(R Z5791 u109 109),Z2078,Z2078⟩,⟨(R u53 Z2818 53),(R Z6829 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4305 u62 62) u126 126),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1436,(R (R Z5181 u62 62) u126 126),Z1436,Z1436⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R Z7007 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4556,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R (R (R Z5395 u62 62) u109 109) u126 126),Z1738,Z1738⟩,⟨Z2410,(R Z6310 u94 94),Z2410,Z2410⟩,⟨Z3353,Z7185,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7242,(R u65 Z21 65)⟩,⟨Z916,Z4599,Z916,Z916⟩,⟨Z1808,(R Z5463 u91 91),Z1808,Z1808⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6400 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z213 65)⟩,⟨(R Z1127 u94 94),(R Z4914 u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2009,Z5708,Z2009,Z2009⟩,⟨Z2690,(R Z6702 u116 116),Z2690,Z2690⟩⟩,⟨⟨Z469,Z3963,(R Z7738 u94 94),Z469⟩,⟨Z1299,(R (R (R Z5027 u62 62) u79 79) u126 126),Z1299,Z1299⟩,⟨Z2140,(R Z5828 u109 109),Z2140,Z2140⟩,⟨(R Z2881 u64 64),Z6898,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z664 14),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1505,Z5228,Z1505,Z1505⟩,⟨Z2267,Z6126,Z2267,Z2267⟩,⟨(R u121 Z3037 121),Z7056,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3542,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4644 u62 62) u109 109) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5507 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2489,Z6470,Z2489,Z2489⟩⟩,⟨⟨Z281,Z3763,(R Z7512 u94 94),Z281⟩,⟨Z1162,(R Z4938 u79 79),Z1162,Z1162⟩,⟨Z2033,(R (R Z5745 u62 62) u126 126),Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6745,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4115 u62 62) u79 79) u126 126),Z7788,(R Z541 u79 79)⟩,⟨(R Z1336 u94 94),(R Z5046 u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2185 u110 110),(R (R Z5858 u62 62) u126 126),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2927 57),Z6923,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z713,Z4480,Z713,Z713⟩,⟨(R u96 Z1583 96),(R (R Z5296 u62 62) u126 126),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2287,Z6206,Z2287,Z2287⟩,⟨(R (R Z3103 u116 116) u128 128),Z7098,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3593,(R Z7322 u94 94),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4684,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1919 u109 109),(R (R Z5579 u62 62) u126 126),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2582,(R Z6546 u94 94),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z341 4),Z3823,Z7599,(R u4 Z341 4)⟩,⟨Z1192,(R Z4967 u79 79),Z1192,Z1192⟩,⟨Z2062,(R (R Z5777 u62 62) u126 126),Z2062,Z2062⟩,⟨(R u117 Z2780 117),(R Z6783 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4234,(R (R Z7841 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1396,(R Z5107 u109 109),Z1396,Z1396⟩,⟨Z2216,Z5962,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z6983,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z731,Z4532,Z731,Z731⟩,⟨(R u1 Z1668 1),Z5331,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6266,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R Z3259 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,Z7367,(R u68 Z166 68)⟩,⟨Z1090,(R (R Z4716 u62 62) u126 126),Z1090,Z1090⟩,⟨(R Z1974 u110 110),Z5675,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2659,(R (R Z6628 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z379 68),Z3862,(R Z7688 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),(R Z5005 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2082,Z5798,Z2082,Z2082⟩,⟨(R u53 Z2822 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4314 u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨(R Z2998 u126 126),Z7013,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R (R Z5406 u62 62) u126 126),Z1752,Z1752⟩,⟨Z2414,Z6326,Z2414,Z2414⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7252 u94 94),(R u65 Z25 65)⟩,⟨Z940,(R (R Z4613 u62 62) u126 126),Z940,Z940⟩,⟨Z1816,(R (R Z5481 u91 91) u109 109),Z1816,Z1816⟩,⟨(R u46 Z2455 46),Z6414,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z225,Z3730,(R (R Z7460 u64 64) u128 128),Z225⟩,⟨Z1135,(R (R Z4922 u79 79) u91 91),Z1135,Z1135⟩,⟨Z2013,Z5719,Z2013,Z2013⟩,⟨(R u53 Z2726 53),(R (R (R Z6712 u64 64) u116 116) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4066 u79 79),(R Z7749 u94 94),(R Z487 u78 78)⟩,⟨Z1310,(R (R Z5032 u79 79) u109 109),Z1310,Z1310⟩,⟨Z2151,(R (R (R Z5835 u62 62) u109 109) u126 126),Z2151,Z2151⟩,⟨(R (R Z2906 u116 116) u128 128),Z6902,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4382,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨Z2271,Z6150,Z2271,Z2271⟩,⟨Z3068,Z7065,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,(R (R Z7291 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4656,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5540 u62 62) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6492 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z306,Z3780,(R Z7525 u94 94),Z306⟩,⟨Z1172,(R Z4948 u79 79),Z1172,Z1172⟩,⟨Z2039,(R Z5753 u109 109),Z2039,Z2039⟩,⟨(R u117 Z2747 117),Z6749,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R Z4158 u109 109),Z7797,Z546⟩,⟨(R Z1340 u94 94),(R Z5053 u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2189,(R (R Z5862 u62 62) u126 126),Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R Z6936 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4496,Z717,Z717⟩,⟨(R u96 Z1637 96),Z5300,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2292,(R Z6226 u116 116),Z2292,Z2292⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7118 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3613,(R Z7333 u94 94),(R u4 Z148 4)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1939 46),Z5585,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2606,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u4 Z351 4)⟩,⟨Z1209,(R Z4972 u79 79),Z1209,Z1209⟩,⟨Z2067,(R (R Z5781 u62 62) u126 126),Z2067,Z2067⟩,⟨(R u117 Z2786 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4240,(R (R (R Z7852 u64 64) u116 116) u128 128),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5141,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨(R u57 Z2948 57),(R Z6990 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z767,Z4543,Z767,Z767⟩,⟨(R u65 Z1698 65),(R (R Z5361 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨Z3317,(R (R Z7171 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3689,(R (R Z7382 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1100,(R (R Z4724 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1982,Z5693,Z1982,Z1982⟩,⟨Z2665,(R Z6646 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z3880,Z7699,(R u65 Z415 65)⟩,⟨Z1231,(R (R (R Z5010 u62 62) u79 79) u126 126),Z1231,Z1231⟩,⟨(R u57 Z2095 57),(R (R Z5805 u62 62) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4328 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1470,(R Z5193 u91 91),Z1470,Z1470⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4579,Z882,Z882⟩,⟨Z1762,(R (R Z5413 u62 62) u126 126),Z1762,Z1762⟩,⟨Z2418,(R Z6342 u116 116),Z2418,Z2418⟩,⟨Z3388,Z7202,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7221,(R u1 Z12 1)⟩,⟨Z901,(R (R Z4584 u62 62) u126 126),Z901,Z901⟩,⟨Z1787,(R Z5424 u91 91),Z1787,Z1787⟩,⟨Z2425,(R Z6362 u94 94),Z2425,Z2425⟩⟩,⟨⟨(R u1 Z176 1),Z3713,(R (R Z7396 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1115,(R (R Z4730 u62 62) u126 126),Z1115,Z1115⟩,⟨Z1998,Z5698,Z1998,Z1998⟩,⟨Z2671,(R Z6666 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3885,Z7720,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5020 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R (R Z5816 u62 62) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2847 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4344 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1485,(R Z5208 u91 91),Z1485,Z1485⟩,⟨Z2248,(R (R Z6100 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z7040,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,Z7260,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4632 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5498 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u46 Z2465 46),Z6438,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z251,Z3739,(R (R Z7482 u64 64) u128 128),Z251⟩,⟨Z1153,(R Z4931 u79 79),Z1153,Z1153⟩,⟨Z2025,(R Z5728 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2735 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z499,(R (R Z4092 u79 79) u109 109),(R (R (R Z7762 u64 64) u94 94) u128 128),Z499⟩,⟨Z1317,(R Z5037 u79 79),Z1317,Z1317⟩,⟨Z2171,(R (R Z5841 u62 62) u126 126),Z2171,Z2171⟩,⟨(R (R Z2911 u116 116) u128 128),Z6910,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z706,Z4402,Z706,Z706⟩,⟨Z1568,Z5267,Z1568,Z1568⟩,⟨Z2278,Z6174,Z2278,Z2278⟩,⟨(R Z3078 u64 64),Z7073,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,Z7298,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z4672,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5562 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z330,Z3787,(R (R Z7577 u64 64) u128 128),Z330⟩,⟨Z1178,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1178,Z1178⟩,⟨Z2050,(R (R Z5759 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u117 Z2752 117),Z6764,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4196 u91 91),(R (R Z7811 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1352,(R (R Z5071 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2200,(R (R Z5868 u62 62) u126 126),Z2200,Z2200⟩,⟨(R u121 Z2936 121),Z6953,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z722,(R (R Z4508 u62 62) u126 126),Z722,Z722⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5308 u62 62) u126 126),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u46 Z2349 46),Z6238,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3233 u64 64),(R Z7131 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3637,(R (R Z7352 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),Z4700,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,(R (R Z5661 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2611,Z6592,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z366 68),Z3840,(R (R Z7659 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1215,(R Z4978 u79 79),Z1215,Z1215⟩,⟨Z2073,Z5787,Z2073,Z2073⟩,⟨(R u53 Z2809 53),(R Z6816 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z595,Z4291,Z595,Z595⟩,⟨(R u96 Z1432 96),(R Z5168 u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2226,Z6010,Z2226,Z2226⟩,⟨(R u57 Z2956 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4550,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R (R Z5388 u62 62) u126 126),Z1729,Z1729⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,Z7229,(R u1 Z16 1)⟩,⟨Z911,(R Z4592 u109 109),Z911,Z911⟩,⟨Z1796,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1796,Z1796⟩,⟨Z2444,Z6390,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R (R Z7443 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),(R Z4907 u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2005,(R (R Z5703 u62 62) u126 126),Z2005,Z2005⟩,⟨Z2680,(R (R Z6685 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z436,Z3950,(R (R (R Z7732 u64 64) u116 116) u128 128),Z436⟩,⟨(R Z1282 u91 91),(R Z5024 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),(R Z5822 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2871,Z6886,Z2871,Z2871⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1497 u94 94),(R Z5219 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2258,Z6114,Z2258,Z2258⟩,⟨(R u121 Z3027 121),Z7050,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7265,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4641 u62 62) u109 109) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2479 u64 64),(R Z6454 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3756,Z7494,(R Z276 u78 78)⟩,⟨Z1158,(R (R (R Z4935 u62 62) u79 79) u126 126),Z1158,Z1158⟩,⟨Z2029,Z5734,Z2029,Z2029⟩,⟨(R u117 Z2739 117),Z6737,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z517,(R Z4112 u79 79),Z7782,Z517⟩,⟨Z1330,(R Z5042 u79 79),Z1330,Z1330⟩,⟨Z2182,(R (R Z5852 u62 62) u126 126),Z2182,Z2182⟩,⟨(R u57 Z2920 57),Z6919,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z710,(R (R Z4416 u62 62) u126 126),Z710,Z710⟩,⟨Z1572,(R Z5288 u109 109),Z1572,Z1572⟩,⟨Z2282,Z6190,Z2282,Z2282⟩,⟨(R (R Z3100 u116 116) u128 128),Z7089,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,(R Z7305 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1018 u116 116),Z4680,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1907 117),Z5571,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2560,(R (R Z6532 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R Z7588 u94 94),(R u4 Z335 4)⟩,⟨Z1182,(R (R Z4963 u79 79) u91 91),Z1182,Z1182⟩,⟨Z2059,Z5774,Z2059,Z2059⟩,⟨(R u53 Z2759 53),Z6776,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,(R (R Z7831 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1366,Z5087,Z1366,Z1366⟩,⟨Z2212,(R (R Z5872 u62 62) u126 126),Z2212,Z2212⟩,⟨(R u121 Z2940 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z728,(R Z4522 u109 109),Z728,Z728⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5313 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z6254 u94 94),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3256,(R (R Z7144 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,Z7363,(R u68 Z163 68)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨(R Z1971 u110 110),Z5669,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2635,Z6606,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z373 68),Z3859,(R (R Z7681 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z5000 u62 62) u79 79) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2079,(R Z5792 u109 109),Z2079,Z2079⟩,⟨(R u53 Z2819 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4306 u62 62) u126 126),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1438 96),Z5182,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2234,Z6033,Z2234,Z2234⟩,⟨(R u121 Z2980 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4558 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5401 u62 62) u126 126),Z1743,Z1743⟩,⟨Z2411,Z6314,Z2411,Z2411⟩,⟨Z3355,(R (R Z7187 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R (R Z7247 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z917,Z4600,Z917,Z917⟩,⟨Z1813,(R (R (R Z5471 u62 62) u91 91) u126 126),Z1813,Z1813⟩,⟨(R Z2452 u79 79),Z6402,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3726,Z7455,(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),(R Z4916 u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2010,(R (R Z5715 u62 62) u126 126),Z2010,Z2010⟩,⟨(R u53 Z2721 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z470,(R (R Z3966 u62 62) u126 126),(R (R Z7739 u94 94) u116 116),Z470⟩,⟨Z1300,(R Z5028 u79 79),Z1300,Z1300⟩,⟨Z2145,(R (R (R Z5830 u62 62) u109 109) u126 126),Z2145,Z2145⟩,⟨(R Z2883 u64 64),(R Z6899 u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4366 u91 91),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u14 Z1506 14),Z5232,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2268,(R Z6130 u94 94),Z2268,Z2268⟩,⟨(R u121 Z3039 121),Z7057,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3543,Z7280,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4648 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5508 u62 62) u91 91) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2498,Z6474,Z2498,Z2498⟩⟩,⟨⟨Z301,Z3775,Z7516,Z301⟩,⟨Z1163,(R Z4941 u79 79),Z1163,Z1163⟩,⟨Z2035,(R (R Z5748 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u117 Z2743 117),(R Z6746 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4116 u62 62) u79 79) u126 126),(R (R Z7790 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1337 u94 94),(R Z5048 u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2186,Z5859,Z2186,Z2186⟩,⟨(R u57 Z2928 57),Z6929,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z714,Z4490,Z714,Z714⟩,⟨(R u96 Z1588 96),Z5297,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2289,Z6210,Z2289,Z2289⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3594,Z7323,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z4685 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R (R Z5582 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2583,(R Z6558 u94 94),Z2583,Z2583⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R (R Z7604 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),(R Z4968 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2064,Z5778,Z2064,Z2064⟩,⟨(R u117 Z2782 117),Z6784,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4236,(R (R (R Z7842 u64 64) u116 116) u128 128),(R u68 Z580 68)⟩,⟨Z1398,(R (R Z5113 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6985,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5333,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6270,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R Z3260 u128 128),Z7160,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3683,(R (R Z7369 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1093,(R (R Z4721 u62 62) u126 126),Z1093,Z1093⟩,⟨(R Z1975 u110 110),(R (R Z5678 u62 62) u126 126),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2660 u116 116),Z6630,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z387,Z3866,(R Z7690 u94 94),Z387⟩,⟨Z1224,(R Z5006 u79 79),Z1224,Z1224⟩,⟨Z2083,(R (R Z5800 u62 62) u126 126),Z2083,Z2083⟩,⟨(R u117 Z2833 117),Z6853,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4316 u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1450,(R (R Z5190 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨Z2999,(R (R Z7015 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z859,Z4568,Z859,Z859⟩,⟨Z1755,Z5407,Z1755,Z1755⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3382,Z7197,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7254 u94 94),(R u65 Z26 65)⟩,⟨Z941,(R (R Z4614 u62 62) u126 126),Z941,Z941⟩,⟨Z1817,(R (R (R (R Z5486 u62 62) u91 91) u109 109) u126 126),Z1817,Z1817⟩,⟨(R u46 Z2456 46),Z6418,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨Z228,Z3732,Z7474,Z228⟩,⟨Z1137,(R Z4923 u79 79),Z1137,Z1137⟩,⟨Z2014,Z5721,Z2014,Z2014⟩,⟨(R u53 Z2728 53),Z6715,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4068 u79 79),(R Z7751 u94 94),(R Z488 u78 78)⟩,⟨Z1311,(R (R Z5033 u79 79) u109 109),Z1311,Z1311⟩,⟨(R u46 Z2154 46),(R Z5836 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z2907 u116 116) u128 128),Z6904,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4386,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1564,Z5251,Z1564,Z1564⟩,⟨Z2272,Z6158,Z2272,Z2272⟩,⟨Z3072,(R Z7066 u116 116),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3564,(R (R (R Z7292 u64 64) u116 116) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4665 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z5549 u62 62) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2505 u128 128),(R Z6493 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z317,Z3782,(R (R (R Z7530 u64 64) u94 94) u128 128),Z317⟩,⟨Z1174,(R (R (R Z4950 u62 62) u79 79) u126 126),Z1174,Z1174⟩,⟨Z2040,Z5755,Z2040,Z2040⟩,⟨(R u117 Z2748 117),Z6751,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4181 u62 62) u126 126),Z7800,(R u4 Z548 4)⟩,⟨Z1344,(R (R (R Z5054 u62 62) u79 79) u126 126),Z1344,Z1344⟩,⟨Z2193,(R (R Z5864 u62 62) u126 126),Z2193,Z2193⟩,⟨(R u121 Z2932 121),Z6937,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4502,Z718,Z718⟩,⟨(R u96 Z1638 96),(R (R Z5301 u62 62) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2293,(R (R Z6229 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7119,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,Z7334,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1942 46),(R (R Z5586 u62 62) u126 126),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2607 u116 116),Z6574,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3831,(R (R Z7642 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),(R Z4973 u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2068,Z5782,Z2068,Z2068⟩,⟨(R u117 Z2789 117),(R Z6796 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4245 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z5144,Z1418,Z1418⟩,⟨Z2222,(R Z5990 u94 94),Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4544,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1700 65),Z5369,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2403,(R Z6286 u116 116),Z2403,Z2403⟩,⟨Z3319,(R (R (R Z7172 u64 64) u116 116) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3690,Z7385,(R u68 Z171 68)⟩,⟨Z1103,Z4726,Z1103,Z1103⟩,⟨Z1984,Z5694,Z1984,Z1984⟩,⟨Z2667,(R (R Z6650 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R (R Z7704 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5011 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),(R (R Z5809 u62 62) u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4330 u91 91),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1471,Z5194,Z1471,Z1471⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z885,Z4580,Z885,Z885⟩,⟨Z1763,Z5414,Z1763,Z1763⟩,⟨Z2419,(R (R Z6346 u64 64) u128 128),Z2419,Z2419⟩,⟨Z3390,(R Z7205 u94 94),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31804 ok31804)
