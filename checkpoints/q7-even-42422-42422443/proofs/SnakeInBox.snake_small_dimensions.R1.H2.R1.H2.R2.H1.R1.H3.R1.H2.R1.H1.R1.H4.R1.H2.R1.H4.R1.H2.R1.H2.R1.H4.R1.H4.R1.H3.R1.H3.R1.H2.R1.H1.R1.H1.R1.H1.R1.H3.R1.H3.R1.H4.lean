import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37326 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490079) (lf 107764890763326) (lf 90119)) (node (lf 15503532199) (lf 1026940570734198874) (lf 15503532199) (lf 15503532199)) (node (lf 14161600707) (lf 9150666044325327929434) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 7969849201842958352398) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 9150666019036560490540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114362766885004) (lf 1044959918186889238) (lf 114362766885004) (lf 114362766885004)) (node (lf 8389501029) (lf 7305604289999667413014) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 9371927874227233570870) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1130512370738184252) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 108861986488346) (lf 2056371) (lf 2056371))) (node (node (lf 103364831690900) (lf 12483338298) (lf 103364831690900) (lf 103364831690900)) (node (lf 101717107974313) (lf 131956025983066) (lf 101717107974313) (lf 101717107974313)) (node (lf 123160269373654) (lf 7674638245168773726220) (lf 123160269373654) (lf 123160269373654)) (node (lf 2056315) (lf 104464611000356) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3522861) (lf 127556503011396) (lf 1204363)) (node (lf 7046897705) (lf 1080989263955099748) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1022395190134030348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 5903633724897170210836) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583311) (lf 139650057355316) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412305) (lf 1022431475360464928) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 7305649325995941199894) (lf 7584211023) (lf 7584211023))) (node (node (lf 7896026202252887867526) (lf 981879285692973100) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 126456320278586) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 15235317828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980582645) (lf 7674638256163890004000) (lf 16980582645) (lf 16980582645))) (node (node (lf 1288063580033433614) (lf 14630838362) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 33539064487963) (lf 136354877866086) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025113761) (lf 5682263785514463297550) (lf 123710025113761) (lf 123710025113761)) (node (lf 139105000128748) (lf 11140825126) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 122887) (lf 3391803) (lf 1818716) (lf 122887)) (node (lf 11611234467) (lf 100067101294636) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1022413881966198798) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 8560027921910960783380) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3457387) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 9372062981116543303732) (lf 16174686377) (lf 16174686377)) (node (lf 712787) (lf 16845668388) (lf 712787) (lf 712787)) (node (lf 132507191877809) (lf 104463671476246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 98961281417223) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 9298122885732774887482) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 124809469689944) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (node (lf 9224227823600260169882) (lf 1026943867054456910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076771388835266596) (lf 5903651735997144842254) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 7674692312553558081592) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1035922479140945964) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214667) (lf 1022425976996937748) (lf 5302214667) (lf 5302214667)) (node (lf 1941707) (lf 104463537258516) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 6241853509) (lf 11811971120) (lf 6241853509) (lf 6241853509)) (node (lf 974931) (lf 127553416003606) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 100064618463286) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 15301640270) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 7674485122781442850828) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 91270471270436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905692598437) (lf 126452897726542) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 9150621006130030886998) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 7674566188674247294990) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 1044936275599786040) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 118760007204926) (lf 548875)) (node (lf 15503646887) (lf 1135026961925505114) (lf 15503646887) (lf 15503646887)) (node (lf 6778560579) (lf 8486529217773582450784) (lf 6778560579) (lf 6778560579)) (node (lf 66527500754985) (lf 107761669537806) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 11879669903) (lf 102266661453876) (lf 11879669903) (lf 11879669903)) (node (lf 129756332327052) (lf 1022413882771505178) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980517101) (lf 84672461881366) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 8855473083357955145782) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 1044959920737026108) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 10335518746) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214813719) (lf 1080966174210916410) (lf 2214813719) (lf 2214813719)) (node (lf 136901614297241) (lf 125359358771296) (lf 136901614297241) (lf 136901614297241)) (node (lf 139652943790294) (lf 7010609501709550452748) (lf 139652943790294) (lf 139652943790294)) (node (lf 1007675) (lf 122056797290532) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3309873) (lf 13288308806) (lf 1597587)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 1022408384273760268) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 999881590580625428) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988683) (lf 3506533) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176731369614) (lf 1144013269854961716) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12396716465226540187664) (lf 16845635616) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194343) (lf 999895884366217238) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 1080958476085460999) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 139650460008506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901719) (lf 124807858061382) (lf 8120901719) (lf 8120901719)) (node (lf 16980549813) (lf 7231952427191074488352) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455625232) (lf 15301910628) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709957996704) (lf 81373390077966) (lf 123709957996704) (lf 123709957996704)) (node (lf 2089087) (lf 7010609521500759752752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1171591) (lf 1171591)) (node (lf 1532075) (lf 11543363628) (lf 1532075) (lf 1532075)) (node (lf 14027399367) (lf 124804099964942) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 6936804515414115024916) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3408241) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 8412553067204515938358) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107619411) (lf 1022425978204897318) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587536) (lf 107762206408726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14563877013) (lf 1035926879268028468) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 9150566947541339553850) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454570648) (lf 16846094424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130775) (lf 108862389141536) (lf 16712130775) (lf 16712130775))) (node (node (lf 29140078338083) (lf 16912539772) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860077) (lf 1144037459110920270) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 7231817309306648477710) (lf 134705812644005) (lf 134705812644005)) (node (lf 3416479) (lf 103366441533496) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3211601) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 8265123224305089069100) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794251) (lf 15234924564) (lf 1794251) (lf 1794251)) (node (lf 1958091) (lf 114359142055956) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1080963973643878454) (lf 12550824099) (lf 12550824099)) (node (lf 7852302357) (lf 1022420481854636088) (lf 7852302357) (lf 7852302357)) (node (lf 111830139851395718072385586) (lf 7231844337501482516506) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 1008906381149601846) (lf 10805797013) (lf 10805797013)) (node (lf 9076626847213796245654) (lf 17046683726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 7231799293808627335180) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496542763149099064) (lf 96768029491236) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 139647037456462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9298276023513268551766) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 87970459942926) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 999903583497863228) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 127556100358206) (lf 1138821)) (node (lf 3288670247) (lf 1035951066443415559) (lf 3288670247) (lf 3288670247)) (node (lf 15369576645) (lf 9150666047623862812768) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 114358739402766) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 12819243151) (lf 117659824472116) (lf 12819243151) (lf 12819243151)) (node (lf 43435743043599) (lf 124804905271322) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941733) (lf 7010483406417541988374) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 117656804573189) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 9372026953419035902006) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 12617474108) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 6789140497428692369440) (lf 991349) (lf 991349))) (node (node (lf 4228128791) (lf 1089614) (lf 4228128791) (lf 4228128791)) (node (lf 1116994424628740264) (lf 138553498501216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 53332555735073) (lf 107761535320076) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056379) (lf 96768163708966) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3522869) (lf 122059750080592) (lf 172037)) (node (lf 12416589993) (lf 1135039056553410672) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 1022425976460066828) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 6789122476433113088020) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187981) (lf 3424615) (lf 1187981) (lf 1187981)) (node (lf 62125695672361) (lf 8855446060660679245876) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948553) (lf 1022420480512458788) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 101165136543766) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 1135001672419213319) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796967) (lf 1080966172667134010) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 16845946950) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 846764697050382368) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (node (lf 105016045559963) (lf 139654889193596) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 6493929531958414721038) (lf 1876195) (lf 1876195)) (node (lf 1720444884832075838) (lf 107763951239216) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1022399588717477908) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 828743701471100948) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 15235072038) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367650955440) (lf 936831192039817238) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7969822190145161576596) (lf 1144013269854748677) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802505339063) (lf 9371972912422530613306) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 2056284) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 8560262115688654241824) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414891845003001860) (lf 17046757502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 1144040757645852750) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 999883789201260558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 7969876246530466807864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3375445) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 8855446056262632734764) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415749) (lf 1022408384944848918) (lf 14027415749) (lf 14027415749)) (node (lf 2056395) (lf 9932865556) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 8043744286519220420662) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262308438036) (lf 101161714286648) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007251) (lf 999887088541499418) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 1035927978913873974) (lf 12684845205) (lf 12684845205)) (node (lf 31339772813353) (lf 126458199326806) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 6493974566855176880140) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641107641) (lf 8560118002699601379364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 1026938371845161046) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 8486511200076538052698) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 999895883829346318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 108864268189756) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 114362363281476) (lf 1138823)) (node (lf 3825541157) (lf 1080987064931844192) (lf 3825541157) (lf 3825541157)) (node (lf 56630151012419) (lf 9372081019704308629600) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807456308923179341512744) (lf 1044957168870948878) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 126455917625396) (lf 11476983951) (lf 11476983951)) (node (lf 12322920481182758518798) (lf 1022408385615937568) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941677) (lf 720658409925640214) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546404981246148614) (lf 11543085061) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 117660227125306) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1044959920871243838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 7231871362397781671968) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079631) (lf 14362402902) (lf 4228079631) (lf 4228079631)) (node (lf 1116994424494424216) (lf 136354743648356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1585320401323032608) (lf 9395994636) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 14020088513050675347516) (lf 104464745218086) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3227961) (lf 122060286951512) (lf 1220741)) (node (lf 3959791659) (lf 1144052852877934716) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 16845471756) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 87970862596116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301739535) (lf 3260777) (lf 5301739535) (lf 5301739535)) (node (lf 1369155862660448272) (lf 9371981916323250487348) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132506252353737) (lf 1022431475628900388) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 999902481436082198) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 12080021509) (lf 5972959257) (lf 5972959257)) (node (lf 65425170178103) (lf 8043744288718243676218) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622509769) (lf 15235416144) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 999903581618815008) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 16107233392) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029098) (lf 1026940568519524430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 7305586271203111387150) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 11811913776) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598023) (lf 3342661) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 1022408384810631188) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 7969840197942238478356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3506547) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (node (lf 5973368901) (lf 1022424879364341808) (lf 5973368901) (lf 5973368901)) (node (lf 958547) (lf 122055857766422) (lf 958547) (lf 958547))) (node (node (lf 6107389979) (lf 12214255621) (lf 6107389979) (lf 6107389979)) (node (lf 105015642841239) (lf 9298276008120105762874) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388745191309338) (lf 16846225512) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2039929) (lf 10738171936) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499043) (lf 125353251864654) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685058221) (lf 1144052852273938510) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 6936696425724523053070) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 114361557975096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646737) (lf 3408215) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 9371972904725949218860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027366541) (lf 972859989528608790) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 6493947550754970746902) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 8486484158687564480566) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 15235219512) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 103364428267546) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 1135007170716205110) (lf 12684894349) (lf 12684894349)) (node (lf 11511025036863824265240) (lf 139652339056726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202833862875) (lf 7969732107153134878732) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521802424) (lf 7969840206738331500580) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10847144912192706764806) (lf 1135024762902249558) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13356277955) (lf 8855473103149164445786) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 7674692289463813898254) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 122058407903292) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 108864402407486) (lf 155655)) (node (lf 12282290339) (lf 1026940570868416602) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 9372026973210245202010) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 999903580410855438) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3227993) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 9298239971626505338924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963874826322060) (lf 10067140630) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315693613) (lf 7969687076654419230742) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 8855446061760190873654) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 972880880249536572) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 114359544709146) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690892) (lf 12483354682) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107974297) (lf 136354072559706) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144037465621479638) (lf 7969786150348663422988) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1024123) (lf 108862657576996) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3211569) (lf 114362497499206) (lf 1335435)) (node (lf 11342766245) (lf 1117018059967332359) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1022399588180606988) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 6789077440436839301140) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206973497100812292) (lf 3391845) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 855780697633505422) (lf 981883680853704756) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434513) (lf 124805307924512) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 999889287296352278) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870386017198214) (lf 1035922481221517356) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6936804533563976614036) (lf 131953878499386) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 16845930564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 999895885037305888) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 15033475168) (lf 1318945) (lf 1318945)) (node (lf 33539064422427) (lf 138553901154406) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622460577) (lf 5903624714399380570126) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703804) (lf 14899527718) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 188423) (lf 3440955) (lf 15570108508) (lf 188423)) (node (lf 12550774955) (lf 8412535047308448284716) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 1022420479036063758) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 91269397528596) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3539307) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 745555) (lf 1022413883576811558) (lf 745555) (lf 745555)) (node (lf 132507057856721) (lf 7674728322658879438870) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877015) (lf 98965106835508) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 9371909862027747311674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930329) (lf 1044959922616074328) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 7969885240535582031904) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013887651) (lf 16912449541) (lf 12013887651) (lf 12013887651)) (node (lf 1548349) (lf 1035951066443415630) (lf 1548349) (lf 1548349)) (node (lf 130307766132933) (lf 6493947546356924235790) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162371) (lf 7969840217733447778360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1144008871808450604) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 1022435872601735188) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 107762072190996) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3424633) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 963870381587415094) (lf 12550856883) (lf 12550856883)) (node (lf 6241853461) (lf 15235153968) (lf 6241853461) (lf 6241853461)) (node (lf 974899) (lf 6493974574551758274586) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 963870384875814966) (lf 14698111115) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 16107044942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 78074720927756) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466033208) (lf 6936768495413189017636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229469349) (lf 138547525812302) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 9371981935014948159574) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 7969714093854136991758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 12348784696) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 122058542121022) (lf 286739)) (node (lf 8486322021408760414342) (lf 1144034160575987719) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6778593349) (lf 8855464099248444571744) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642341) (lf 108861181181966) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 12819243175) (lf 837768491972378676) (lf 12819243175) (lf 12819243175)) (node (lf 44535523139655) (lf 1022420479841370138) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974509) (lf 6493974572352735019030) (lf 1974509) (lf 1974509))) (node (node (lf 12147925139) (lf 98965106622469) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 9150620988537844842550) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881943) (lf 1130531062436134972) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 14899429402) (lf 2007157) (lf 2007157))) (node (node (lf 2214813711) (lf 1135009369605242938) (lf 2214813711) (lf 2214813711)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (node (lf 1843297) (lf 7969840193544191967244) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 11006607396) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3375413) (lf 14899789894) (lf 1597603)) (node (lf 11879653541) (lf 1144040757645852679) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 1022413881831981068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 82473304375316) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155211) (lf 3539301) (lf 1155211) (lf 1155211)) (node (lf 1071961176731336846) (lf 8855401024664405458996) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 1022408385884373028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 96767089967126) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 1080958477629521964) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 963872580610670650) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 124809469542470) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 7969822190140798730272) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813465) (lf 15301640199) (lf 15100813465) (lf 15100813465)) (node (lf 94905178115550791936065562) (lf 139654083887216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709555343520) (lf 5682272792713718054926) (lf 123709555343520) (lf 123709555343520)) (node (lf 1720444884832141422) (lf 7969840213335401267248) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1237127) (lf 3244349) (lf 1237127) (lf 1237127)) (node (lf 1400971) (lf 117659287601196) (lf 1400971) (lf 1400971)) (node (lf 14564270279) (lf 1044959917650018318) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 7231952420594004721684) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9150422830154240180278) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1022435873809694758) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 891795195766030358) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416458905) (lf 1035926879402246196) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 9298140900131284402234) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117012018962432152) (lf 127558583386204) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130743) (lf 936836689597956128) (lf 16712130743) (lf 16712130743))) (node (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 1035953265466703950) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 7305604285601620901902) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 855785090444673080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3244369) (lf 1646727) (lf 1646727)) (node (lf 103915728511141) (lf 8412697176895033917484) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 16845537300) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 972858889547218964) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1116992771199713334) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262711205956) (lf 1022421581366280248) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2023669) (lf 7305631313796454940698) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 1026920779524898870) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651826838) (lf 119861129461846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 7969669056758351577100) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905775456473) (lf 7674674287159932289060) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412526037914533249156) (lf 1008923973335646294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 9372062999808240975958) (lf 8523341879) (lf 8523341879)) (node (lf 131407143297191) (lf 90169483231246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 104466221613116) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 7674737355146901635140) (lf 1204357)) (node (lf 3825541159) (lf 1035951068658057312) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 9298240000213807661152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 118756785979406) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 16040583345) (lf 119858847760436) (lf 16040583345) (lf 16040583345)) (node (lf 61028197523471) (lf 1044959918455324698) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 7231844335302459260950) (lf 15906676909) (lf 15906676909))) (node (node (lf 3691192343) (lf 810742499986800684) (lf 3691192343) (lf 3691192343)) (node (lf 134702859493557) (lf 9298276005921082507318) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976631447) (lf 16845865020) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 6936714450018637217824) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128783) (lf 1105998) (lf 4228128783) (lf 4228128783)) (node (lf 1116994424628740248) (lf 139653010145376) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287299617) (lf 108861046964236) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3359031) (lf 13959397456) (lf 303109)) (node (lf 15637815465) (lf 1144046255204073479) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 1022431474018287628) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803241) (lf 6936696429023057936404) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11611021453) (lf 3457383) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 9150611980239078457396) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079633) (lf 1022421580024102948) (lf 16175079633) (lf 16175079633)) (node (lf 2089199) (lf 7305757412386998288406) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 1144008871808172039) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 1116994970222968890) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 1022435876628267088) (lf 8120901705) (lf 8120901705)) (node (lf 8121147495) (lf 999902482107170848) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (node (lf 103916399648923) (lf 1026938369496236110) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 6936651389728249266190) (lf 1892579) (lf 1892579)) (node (lf 14093884496544902529086) (lf 108863462883376) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3547567) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 1022401787740766228) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 8560117993903508357140) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 16845684774) (lf 14698569875) (lf 14698569875)) (node (lf 1085497268139327664) (lf 999913476552523798) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269787) (lf 1144013270459334708) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 9150666026733141884986) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 1859806) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 118757993938976) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414894044026257412) (lf 117656804573262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685107381) (lf 1135039055815114830) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 84671925010446) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227913) (lf 882806688208945208) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3424597) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 9150593961442522431532) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027415693) (lf 1022420479572934678) (lf 14027415693) (lf 14027415693)) (node (lf 2056363) (lf 14899380244) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 8855401025763917086774) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711091220) (lf 124806918537272) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2007219) (lf 87971265249306) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 1080963975053443126) (lf 12684845197) (lf 12684845197)) (node (lf 66524279136309) (lf 131955757547606) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 7674566187574735667212) (lf 8389369947) (lf 8389369947)) (node (lf 136904835801273) (lf 101166076067876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10846928731713944436742) (lf 1035945571099918422) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325175) (lf 8855446081551400173658) (lf 17114325175) (lf 17114325175)) (node (lf 8781695141208057757862) (lf 96766553096206) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 8560226102284798001212) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 118760409858116) (lf 1204359)) (node (lf 7046766629) (lf 1135030260460388448) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 9298276032309361573990) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 14899331086) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 12819193999) (lf 131953475846196) (lf 12819193999) (lf 12819193999)) (node (lf 12322920480632667160590) (lf 1022420480244023328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 999887088273063958) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 11543814188) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 119859250413626) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 12751495230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958565) (lf 7969741125347505913888) (lf 958565) (lf 958565))) (node (node (lf 4228046863) (lf 14630469637) (lf 4228046863) (lf 4228046863)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 14899314700) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14020088513050675216444) (lf 108862791794726) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1351813) (lf 3277113) (lf 14496268376) (lf 1351813)) (node (lf 3959775267) (lf 98967589650476) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 1022398488803180558) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 7231862348601457147924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593089371192508422) (lf 3342697) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 9150666023434607001652) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 124805576359972) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 103364159832086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 12080685108) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 8412679170193105797178) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 16846028880) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 104464342564896) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029082) (lf 1117012562409111630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731139018789) (lf 675618015605342222) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678910) (lf 14899609648) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 335889) (lf 3162439) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1022418280415428628) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 999902481301864468) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3539315) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 5973368853) (lf 1022425978875985968) (lf 5973368853) (lf 5973368853)) (node (lf 958515) (lf 10067083286) (lf 958515) (lf 958515))) (node (node (lf 50031738707979) (lf 12214902838) (lf 50031738707979) (lf 50031738707979)) (node (lf 100617327796375) (lf 14362001486) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 5534662810227242549260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528440295481) (lf 1044957170078908448) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692565667) (lf 125351037091847) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971885) (lf 8412697199984778100822) (lf 139100905971885) (lf 139100905971885)) (node (lf 65427989127239) (lf 7010483402019495477262) (lf 65427989127239) (lf 65427989127239)) (node (lf 3178765) (lf 972878680756518968) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384601) (lf 3424599) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 8855473077860397006892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513037) (lf 124804636835862) (lf 15906513037) (lf 15906513037)) (node (lf 7584194661) (lf 6936669408524805292054) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 8855419040162426601526) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788950) (lf 16845832248) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 7969849208440028119066) (lf 2023603) (lf 2023603))) (node (node (lf 12684796045) (lf 1144014369366392839) (lf 12684796045) (lf 12684796045)) (node (lf 94300641405253634983526424) (lf 123159932829786) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140202833862871) (lf 90169349013516) (lf 140202833862871) (lf 140202833862871)) (node (lf 9187586568371679461560) (lf 846766896073637924) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11342766243) (lf 1144031961552699399) (lf 11342766243) (lf 11342766243)) (node (lf 13624713411) (lf 9150621008329054142554) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 846754801445732366) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 12617220156) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286727) (lf 3211553) (lf 114361960628286) (lf 286727)) (node (lf 15503515811) (lf 1117012563281772634) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 9298276025712291807322) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 104463134605326) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 9298276000423524368428) (lf 11879669927) (lf 11879669927)) (node (lf 129756332376204) (lf 16845553686) (lf 129756332376204) (lf 129756332376204)) (node (lf 8389500973) (lf 693636812161368086) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 9150593966940080570422) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1022435875286089788) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 118757591285786) (lf 1859763) (lf 1859763))) (node (node (lf 103364428988556) (lf 102263641718842) (lf 103364428988556) (lf 103364428988556)) (node (lf 136901614297269) (lf 138553095848026) (lf 136901614297269) (lf 136901614297269)) (node (lf 139653010940122) (lf 96766418878476) (lf 139653010940122) (lf 139653010940122)) (node (lf 1040507) (lf 114360215797796) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3244337) (lf 118760544075846) (lf 1597579)) (node (lf 11879653543) (lf 1135032459483644004) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 1022401787203895308) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835915945) (lf 7674521155976508391444) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206988890263601156) (lf 3424613) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731369638) (lf 1080962874132250676) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192777) (lf 1044959918857977888) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 999890386807996438) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870385950048390) (lf 1035922479140667399) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 136351925076026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1022431477910601798) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830169) (lf 15033491552) (lf 6509830169) (lf 6509830169)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709958062288) (lf 7674512145478718750734) (lf 123709958062288) (lf 123709958062288)) (node (lf 139105000128700) (lf 6936804530807277813808) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 319495) (lf 3473723) (lf 15571075176) (lf 319495)) (node (lf 11611234443) (lf 9150404810258172526636) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1022431474152505358) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 6936768486617095995412) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3285391) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 102266795671606) (lf 132503030833321) (lf 132503030833321)) (node (lf 680003) (lf 1022420480646676518) (lf 680003) (lf 680003)) (node (lf 132507057660081) (lf 7969876227838769135638) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780629) (lf 981883683739484212) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407757334) (lf 8412697184591615311930) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454570696) (lf 14496325720) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114800375) (lf 891800693324169248) (lf 17114800375) (lf 17114800375))) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064504365) (lf 1080987063388209230) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132901) (lf 6936669404126758780942) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227907) (lf 846777891189915704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187975) (lf 3490127) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 8412679162496524402732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 124804502618132) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 108861583835156) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 981884780365332534) (lf 12282388643) (lf 12282388643)) (node (lf 5973254165) (lf 11812167728) (lf 5973254165) (lf 5973254165)) (node (lf 811059) (lf 6936696432321592819738) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 981884783251111990) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 16643981390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 6051198665889813790732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 113643491687329514818043960) (lf 7010555471708161441828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125906229502117) (lf 139646433083397) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341815) (lf 9298239994716249522262) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 720654011879129102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326221) (lf 14899675192) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 12751437886) (lf 548899)) (node (lf 1384489) (lf 1026943867054456839) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 9371972933313251541088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 936826793993306126) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812062219) (lf 3440987) (lf 1812062219) (lf 1812062219)) (node (lf 11879637135) (lf 8855274923874838855732) (lf 11879637135) (lf 11879637135)) (node (lf 44535523139599) (lf 1022431474957811738) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177901) (lf 6789122477532624715798) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147957909) (lf 100064618266629) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 9298194941127789690934) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 12617277500) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 127553684439066) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128795) (lf 1135009369739460666) (lf 4228128795) (lf 4228128795)) (node (lf 136901614280857) (lf 131956428636256) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800657) (lf 103363488743436) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089211) (lf 14899511332) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144040758250029158) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789254) (lf 1022420478901846028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 5903651739295679725588) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11610988683) (lf 3359079) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176328683662) (lf 9150548929844295155764) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12396716473473078722576) (lf 1022413883442593828) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974511) (lf 6936804516513626652694) (lf 1974511) (lf 1974511))) (node (node (lf 3825410071) (lf 1116987273641295879) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 981886979388588090) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1044959921408114758) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982748852) (lf 828750298540867616) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15100813457) (lf 15301927012) (lf 15100813457) (lf 15100813457)) (node (lf 94905178124557991190806554) (lf 138555109113976) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 5903633721598635327502) (lf 827491) (lf 827491)) (node (lf 14093884496544902529086) (lf 103365904662576) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 119858310889516) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 15234875406) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 7674674278363839266836) (lf 1007727) (lf 1007727))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 9297996782744185028662) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 124805710577702) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 999907978994302998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563942553) (lf 1080962875676033076) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 9150593969139103825978) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187843141784) (lf 811100) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 999913477223612448) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423171021246464044) (lf 1135032458745249870) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 134705543946405) (lf 7969687072256372719630) (lf 134705543946405) (lf 134705543946405)) (node (lf 3383707) (lf 999903583229427768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3260753) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 9298140892434703007788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 118757188632596) (lf 1859787) (lf 1859787))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 1135007169977630774) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711205908) (lf 882806688678707256) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2056437) (lf 7969714100451206758426) (lf 2056437) (lf 2056437))) (node (node (lf 12684894363) (lf 1026920779659116598) (lf 12684894363) (lf 12684894363)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 999881590043754508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775325369) (lf 7969822192339821985828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113556504708) (lf 1026938371710943318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 7305658328797149446158) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 999906882032795708) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 8560181070686570725444) (lf 1335429)) (node (lf 7046766631) (lf 1080987063388209157) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 9372026976508780085344) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 122055320895502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 123157382692916) (lf 16040468623) (lf 16040468623)) (node (lf 12322920481182758551622) (lf 15234973722) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2072813) (lf 7305631311597431685142) (lf 2072813) (lf 2072813))) (node (node (lf 5838659603) (lf 819749699241558060) (lf 5838659603) (lf 5838659603)) (node (lf 101716973625493) (lf 9372062982216054931510) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 972881979761164350) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 738678305993293856) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127759) (lf 14362001413) (lf 1812127759) (lf 1812127759)) (node (lf 9150418326558640242840) (lf 126459138850916) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1585320401323098192) (lf 114358605185036) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 68726792364093) (lf 103365233573926) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 565253) (lf 3424567) (lf 14899871824) (lf 565253)) (node (lf 15637881001) (lf 1135043454599921784) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 124803965747212) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 7305631310497920057364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1417357) (lf 3506535) (lf 1417357) (lf 1417357)) (node (lf 1369121227708629008) (lf 9371972909123995729972) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206673) (lf 1022424878559035428) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 7969840199041750106134) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 819754097153851444) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 1135009369000886330) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 124808529150032) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 103364830920736) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885984291) (lf 16107217008) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 1117010363385823310) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 7010438366023221690382) (lf 1859779) (lf 1859779)) (node (lf 140204310257855) (lf 114361021104176) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 204807) (lf 3178821) (lf 204807) (lf 204807)) (node (lf 26941055131661) (lf 131952938975276) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564335817) (lf 1022405086275698708) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 101165002326036) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3424627) (lf 9731956877) (lf 9731956877)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (node (lf 981902380672499858) (lf 1022418282294476848) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 114359276273686) (lf 974965) (lf 974965))) (node (node (lf 6107127827) (lf 837769595174993974) (lf 6107127827) (lf 6107127827)) (node (lf 135802102669463) (lf 9298239979323086733370) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374922) (lf 2056414) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577781943) (lf 122056528855072) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274414894044227608580) (lf 119855827861582) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12685107373) (lf 1144046255204073550) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 6125039686479826386958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 107764488110136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3473749) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 9298167914032467279916) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624713357) (lf 855766399216762902) (lf 13624713357) (lf 13624713357)) (node (lf 1663147) (lf 127553281785876) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 9150548930943806783542) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 101163324899384) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 96767358402586) (lf 2056439) (lf 2056439))) (node (node (lf 10805747853) (lf 1116992772072472630) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136297) (lf 136353804124246) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 87970325725196) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 7010609514903689986084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10847144904496058220550) (lf 1117010364392734806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 139650796044470) (lf 9150593986731289870426) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076843046387410583718) (lf 6936804512115580141582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 114361826410556) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 13154091076) (lf 1335431)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 9372081023002843512934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 127552879132686) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 136351522422836) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 1022424878290599968) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 87970996813846) (lf 7584211047) (lf 7584211047))) (node (node (lf 819738705199775878) (lf 11543830572) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702859460773) (lf 123157785346106) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 16845881406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 8560036935707285307424) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288063580436119574) (lf 14630821978) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 34638710399003) (lf 139653278580836) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179345) (lf 127552744914956) (lf 123710025179345) (lf 123710025179345)) (node (lf 14020088513050138345532) (lf 114360350015526) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1613957) (lf 3309881) (lf 14899937368) (lf 1613957)) (node (lf 3959775243) (lf 810742496161595436) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1022399588314824718) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 7674584206371291693076) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79174434898054) (lf 3359083) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879686289) (lf 9298239976024551850036) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898621072) (lf 1044959919126413348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111225344864161882050265136) (lf 7969849206241004863510) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893333) (lf 12080021511) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 8855401027962940342330) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 118753900331096) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 7674728328156437577760) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013838499) (lf 16644087928) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 1135026961187029070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280644) (lf 999881590177972238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555360443547838) (lf 127555160834096) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 598033) (lf 3211591) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 981879282807193644) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214723) (lf 1022420479438716948) (lf 5302214723) (lf 5302214723)) (node (lf 1941731) (lf 8560136008302017871892) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (node (lf 6241804357) (lf 124806381666352) (lf 6241804357) (lf 6241804357)) (node (lf 1007735) (lf 1044957169407819798) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 12214919222) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 14630469710) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 5903597691702104670220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66527500640313) (lf 14899478560) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229436579) (lf 125353386082382) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091061) (lf 9150566962934502342742) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 7231844330904412749838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195149) (lf 118759604551736) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646745) (lf 3473751) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906414733) (lf 124809469149206) (lf 15906414733) (lf 15906414733)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9150566945342316298294) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 1022421581634715708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056419) (lf 999903581216161818) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 1144014369970962486) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11511308765289750265880) (lf 125358956118106) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 140202699612375) (lf 91268860657676) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531562716496056) (lf 8560136017098110894116) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 100616656707747) (lf 1144031962157006934) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161584323) (lf 9298194960918998990938) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 999902480899211278) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293463) (lf 14899707964) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286731) (lf 3244321) (lf 999917877283455038) (lf 286731)) (node (lf 127005875298467) (lf 1135026961791287386) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 9372081016405773746266) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 7674728318260832927758) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812045835) (lf 3293529) (lf 1812045835) (lf 1812045835)) (node (lf 12819243179) (lf 100067638165556) (lf 12819243179) (lf 12819243179)) (node (lf 129755929673868) (lf 1022405086678351898) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 999883789738131478) (lf 16175177957) (lf 16175177957))) (node (node (lf 3556974613) (lf 3506559) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740181) (lf 9371972910223507357750) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 124807186972732) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 122056126201882) (lf 1728691) (lf 1728691))) (node (node (lf 103364831641740) (lf 1026922978548154426) (lf 103364831641740) (lf 103364831641740)) (node (lf 136901614297257) (lf 139652607492186) (lf 136901614297257) (lf 136901614297257)) (node (lf 139653010940118) (lf 101164465455116) (lf 139653010940118) (lf 139653010940118)) (node (lf 1007707) (lf 118758262374436) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3260721) (lf 122059078991942) (lf 1335443)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 963880284776317062) (lf 1022407284762116108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 7969669061156398088212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206988890464952324) (lf 3457381) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1071953479747289230) (lf 1135006070466002996) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12396644407632502259728) (lf 15235022880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735119) (lf 91269531746326) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 1035922481355735084) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 138550948364346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 1022435875957178438) (lf 6510288983) (lf 6510288983)) (node (lf 16980549861) (lf 6936804522011184791584) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830161) (lf 15301640197) (lf 6509830161) (lf 6509830161)) (node (lf 94905178124558541550665754) (lf 136355548954736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958062240) (lf 666610816350584846) (lf 123709958062240) (lf 123709958062240)) (node (lf 139105000063164) (lf 101166881374256) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 1400995) (lf 102266124582956) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 1022435872199081998) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 96766955749396) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3375473) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 837769591484006454) (lf 132503030833297) (lf 132503030833297)) (node (lf 679955) (lf 1130506871703568422) (lf 679955) (lf 679955)) (node (lf 132506789224625) (lf 999906879482658838) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393365) (lf 1026919677798285319) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 8855419042361449857082) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627905540248) (lf 15235481688) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130791) (lf 999907979665391648) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 1135030259721961550) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 7010456380421731205134) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293443) (lf 8560136028093227171896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253511) (lf 3178833) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 9371909854331165917228) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 1044959918052671508) (lf 1663171) (lf 1663171)) (node (lf 2056431) (lf 936830092528189460) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3473785) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1026920777310126134) (lf 12282388627) (lf 12282388627)) (node (lf 6241689621) (lf 16845766704) (lf 6241689621) (lf 6241689621)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 981884783385329718) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925142) (lf 16912449614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 81373255860236) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543862660726840) (lf 7969786163542802956324) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6641602578041397330052) (lf 139646433083399) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 9372026971011221946454) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 999887087736193038) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162383) (lf 127555697705016) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 14899724350) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1026943869403299936) (lf 2751782949) (lf 2751782949)) (node (lf 15369543875) (lf 8855473106447699329120) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227497) (lf 999913476015652878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 16040468647) (lf 12080234548) (lf 16040468647) (lf 16040468647)) (node (lf 44535523106831) (lf 1022435873004388378) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 6936696430122569564182) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 1105925) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 9298239977124063477814) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 15235252284) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 6125057710773940551712) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214780943) (lf 638981) (lf 2214780943) (lf 2214780943)) (node (lf 833265998702641304) (lf 136354475212896) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555800609) (lf 104463000387596) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056411) (lf 127554355527716) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3473717) (lf 118761215164496) (lf 106501)) (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 1022421578413490188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 6051252713483388846100) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11611021453) (lf 3408231) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 1022418281489170468) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 999900282412793878) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 1135001672419213317) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 1026922976333381690) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 15235334214) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 101165807632416) (lf 2023543) (lf 2023543))) (node (node (lf 123156108083344) (lf 15435874309) (lf 123156108083344) (lf 123156108083344)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 6124994650483552600078) (lf 843875) (lf 843875)) (node (lf 1720444884832141374) (lf 104465416306736) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1630343) (lf 3309885) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 123156845821996) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 16845488142) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 7969822183543728963604) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 12214452278) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1044959919260631078) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 108861718052886) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14564139161) (lf 1116991671687872519) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 8486529196882861523002) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454455960) (lf 1859676) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 114359947362336) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 17046683655) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423205656064065580) (lf 1135033558256894030) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9003074085041039229124) (lf 693632414114856974) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178761) (lf 104465953177656) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3342673) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 9371927868729675431980) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504331) (lf 1022407285433204758) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 122055723548692) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1144014369366589494) (lf 1482805) (lf 1482805)) (node (lf 12544308436063285182484) (lf 1022424879901212728) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007267) (lf 720660608948895770) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 1035927978779656246) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 82472767504396) (lf 6510321755) (lf 6510321755)) (node (lf 136905641238745) (lf 828752497564123172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113757855876) (lf 1026938369496236039) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866551) (lf 8412724223781565628506) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 91268994875406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 107764756545596) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 108864805060676) (lf 1597573)) (node (lf 3288670245) (lf 1080987063388209159) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 9372063005305799114848) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 9530212366) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 12819194023) (lf 125356405981236) (lf 12819194023) (lf 12819194023)) (node (lf 12322920481182758551566) (lf 1022407286104293408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484269) (lf 7969714098252183502870) (lf 16980484269) (lf 16980484269))) (node (node (lf 5838921751) (lf 837764097751072812) (lf 5838921751) (lf 5838921751)) (node (lf 134702591025317) (lf 12482887738) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 138003609010238) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024117) (lf 8560027928508030550048) (lf 1024117) (lf 1024117))) (node (node (lf 4228079639) (lf 14362386518) (lf 4228079639) (lf 4228079639)) (node (lf 1116994424628641944) (lf 131956697071716) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1585320401323098144) (lf 118756651761676) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14020088513050675347548) (lf 999903582021468198) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155205) (lf 3178809) (lf 127557308317776) (lf 1155205)) (node (lf 1400875) (lf 1144052852273938439) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 7674566191972782178324) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 9150620987438333214772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948497) (lf 1022425978070679588) (lf 16174948497) (lf 16174948497)) (node (lf 62129454063665) (lf 846759199492243478) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 837768495663366196) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 1144016568389845050) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297584074776) (lf 1044959922079203408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 7969849211738563002400) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422855203) (lf 16107044871) (lf 3422855203) (lf 3422855203)) (node (lf 105015911211163) (lf 1144031961552699470) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 7231799294908138962958) (lf 1859747) (lf 1859747)) (node (lf 140203773386943) (lf 118759067680816) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335879) (lf 3195205) (lf 335879) (lf 335879)) (node (lf 33538124898341) (lf 136350985551916) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 1022407285298987028) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 7674692292762348781588) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3473779) (lf 10805715087) (lf 10805715087)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (node (lf 6241853523) (lf 1022420481317765168) (lf 6241853523) (lf 6241853523)) (node (lf 958563) (lf 118757322850326) (lf 958563) (lf 958563))) (node (node (lf 6107127819) (lf 837769595309211702) (lf 6107127819) (lf 6107127819)) (node (lf 105015642841255) (lf 9372026955618059157562) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388745191374874) (lf 15571116136) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577650871) (lf 1044923081460252704) (lf 16577650871) (lf 16577650871))) (node (node (lf 99517145063587) (lf 123154362794062) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091067) (lf 1135043453861691470) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 6493974567954688507918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 108863999754296) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3359063) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 8855464070661142249516) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513093) (lf 1022425977131155478) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023323630321834) (lf 5903651740395191353366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9298122883533751631926) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 12348842040) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 6936804518712649908250) (lf 2023651) (lf 2023651))) (node (node (lf 12684894357) (lf 1135007170581987382) (lf 12684894357) (lf 12684894357)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (node (lf 123710025195735) (lf 7010501415318493364236) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 7674692301558441803812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120682653817520134) (lf 1135024762768031830) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4765294659) (lf 9298167939321234718810) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 101164599672846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 118759872987196) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 14899773508) (lf 1597575)) (node (lf 7046832169) (lf 1035953267681312868) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 9372081028500401651824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835916005) (lf 5682272796012252938260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 138550545711156) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192783) (lf 1022425977802244128) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 6125057705276382412822) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 94567060324396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702859460757) (lf 125356808634426) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 124807723843652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958517) (lf 91270202834976) (lf 958517) (lf 958517))) (node (node (lf 1288063580436086798) (lf 14630469639) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 33539064487979) (lf 131956831289446) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025179297) (lf 5534689832924518449166) (lf 123710025179297) (lf 123710025179297)) (node (lf 114852565098911132447113276) (lf 118758396592166) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3359035) (lf 127557845188696) (lf 1105927)) (node (lf 1417387) (lf 7896017206044386557996) (lf 1417387) (lf 1417387)) (node (lf 7047028805) (lf 1022405085873045518) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 7969732111551181389844) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 9372026952319524274228) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 15235055652) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 999903580947726358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (node (lf 93694038668630720082395158) (lf 9150548933142830039098) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043033) (lf 124809066020952) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 882793494069411872) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 1144034160575987790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 82472901722126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1148555359906676926) (lf 7231970454783723536440) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 598057) (lf 3227975) (lf 598057) (lf 598057)) (node (lf 59926672416781) (lf 1026915279751987244) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107553867) (lf 1022421578950361108) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 103364025614356) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 138550679928886) (lf 12148170915) (lf 12148170915)) (node (lf 5570600981) (lf 1044959919931719728) (lf 5570600981) (lf 5570600981)) (node (lf 974947) (lf 14899396630) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 100064484245558) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322647) (lf 15033172046) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 6493893502061884063756) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466164312) (lf 127554087092256) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413531813) (lf 126452763508814) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 9371927891819419615318) (lf 16980091053) (lf 16980091053)) (node (lf 61029808136231) (lf 7305631307199385174030) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244301) (lf 122058139467832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646761) (lf 3490135) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 9298194935630231552044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129756332376260) (lf 138003608682518) (lf 129756332376260) (lf 129756332376260)) (node (lf 7584194605) (lf 7231817313704694988822) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 9298140897932261146678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 1022425979681292348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 104463939911706) (lf 2056403) (lf 2056403))) (node (node (lf 87971266199692) (lf 12482723845) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511308765289616048152) (lf 126458467762266) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1144037465621479638) (lf 7010555458514021908492) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121530463204868280) (lf 103365099356196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12282306727) (lf 1008926172358901850) (lf 12282306727) (lf 12282306727)) (node (lf 13624729795) (lf 9371981937213971415130) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 103363622961166) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359007) (lf 127555966140476) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26a485f51b5887210fc6988d23009e00f404051b384621e441f08385235e26a48d8c6730cce42fc0408049055946be3c6879107e9203e46e880ea3431bf433387910dda189c8d086cb0ba209ac1f051ad81b602028d5c4c30ade15528d4c90522fa44528d3c14f010146965cd91a38d0a29428d0c6fd0dea1c943138777061e17428cfc23907920ea28cec2bf0d5a0aa28cdd0570e2e191c3cb51998752462c2ae519789961004213519586da0d9407c8141023d464e8b2856b0cee134c26882452323090401643bd87aa0ef28c7c2eb05d24472893c78d0d66449a8c6c78705a605648348557231721244298892a3131e343a686af0f75461e3c483e7225d41f683e8888a2c71d0c8b15185847208ec0e6514b81c606ba883d14b0f7521ee472887a917b196435c91071179219644f8864a307053c118918181ce02028bfc853109145f646788b2a1eb1e241f390f4a2f71e2416983e507491eb647e883f0f0a1eb437183a48a43127429051799132165a8bbd08311dd45d635d82af054945ce2648554a2e31e240ac8558a2df01fc164516d883634ba8b5c8f3113145a639c86a30f55459e06c80bca2cb19b4381856aa2c7045c1a351158836178244ec89d2229458631b915f84620e628aec51506d9456e2298080a2b3127488fc5f90d91413e3c8904d077e413c17482eb223d41e63c887a50f4e1bcc83c47d58faa0182826c7910cea0934127904ca2af201c41cc8dd10714556117863c907b225441e5153899213ea8a8c79107e21efa8a7c5e90c75453634586c8a26f1a7c89b514b8df60ee28a4c69f0f5523064608658a28f1aac3dc51458f4a1bc42b251438e9e1ee28a0c7910ace1c1c1e047c98f9223c23e6c7cd11de1e6289fc2490ced44f688e8676a26f1e1c44e9137222944ae895887aa2731a6489c513b84860f5489cc0b504fd44de44487ab0f9a1b544778796a26b23fc44451158f0e15642ab864f22291ec63c287b0a2671a9c3d851318d561efa897c73d0f5d22763c188fd12021f343e488ef111644ba3e5c7cb1139439603090e506fd44be2ac85570c8e1b643cb512d81f204922a4c52709f515162a2807d0a91148615786be8a37148437c851aa257239448151298f0a1ce435187ac8bcb16bc2f2512787e21eea892c3f30f75448e3e688bd0cb122463e58890a0db1e14891879711de1f3444488fd20d9448e22f86a70f0a1b5436c87ab20f61552890c8f31115447e237846d0059447623584670059446e3d5907ba0f6222a88cc09b0806040401651179162240a88ac6e10f55444e2da85b70059444639d87aaa21f1a543d3510d8d76442e47888f31191442682888c6a20f23fc46351058d3e440e3c287aca20316c4393868f0ba143fe2d886931e2d43f605a827ca1f743bc47e48b191ca22c21c9c3930cb121f645988cf10f943e632c888f119e230287bc0b5050143d616983a4a1e7130427c47ab8f0a1eaa878c88921df23fc47750ed8d62082a875c0f1021d43a6358909ca1cf0df403090e590761f5646287d4a1c70b9c38480fd06cd43861fc8428a1bf00ec11181b903d50cb61a7838e86470c8c379832ca1bb23b440250db8996159a86cc0f701ea1c2286bc2dd0771435608e8757023d434e16d8366a0971d5482550d18df61c1c28c50cf8a02142438450cd8202158426a50cb8072051c04050b38bd2113485945eb8b6617ac33b50c9837207a2860c04f2181431e1e48840a18b3c5c33b878f02cd430e348868b0c7143061ff8426a09341242168f1d888e112423f4f178f22090c33b4f0f9e1e3c741078f169e1f085410d8f0ea167013485950bf809a089c04050bd8d660fd285dc21d06f138ce0b781731c6542e62b18676a16f08fc34c90b588d219da852d0a5056942ce105802b085542c6027844d010142be7af86b71e9d42b61cb838f0e4a0caa855c16902da0caa854c30f071d429e0ba81790655429641190a391da203284dc04d21354276111909ca1430e343138a96a13f052c0d7509d809a06e4105509b84160054040485b91d6216a84cc4af0101425e3c190950ab20e9c44486db0f9a23bc3cf50958f0620fc42387cd0f9623bc44885570ab21b64323879ea1271e2c34787270f4542463c2873d07d61eca847c45701014236845879f11de1f3441f88d1074a1954374508b8c86192437483a5211323544728842a10f01d42a350858982149c27c508391fe20fa840c78505a61cf41d6907fa0c61eb283ec8ff112d41ee3e48900a0bb16b438e868320b941e633183b8a0ef0b7419550758a4e1652839c5b10b9d41c63ab8708a0df1e3c234856aa0db1e14353845f0f561b842aa506b88a21dd2834c1590759067608b819ca0cf103c01650658e321a141e58798a0bf11a4243505b8f0a4192420c78520be1f34477905b10821f2448090658f5e1ec436a86410f31416e1d386db20b5418e480906191e6210282fc785107e23f41d386e30f5d41760e585c0a0b70ea43248798a0b31e14444888b0f9a1f2447789010f2e19043d543bd84860ef245fc65912020e4e47988be87230e4c03d8390a0af1e1c26185730aa941561fc84470e46104a829c78702b20ea2828c8ff11f9413e2b58707077d41362b584d109a600b2825c5b30d6208242fb504987fe10ba823c7510f8118de03a807b059118d631a807f0c6d) (ReplayFast.packedGroup 6 0xb8c1b2497d8e46189c2e7427184e200dc01e8671090d22de46788a69107339c660825b18711f4e1f58ac48f671a8c2f0478191ba1f4c03046fd89561bd645b806084e3334c37691b90dfa18cc3338a030d9e09c43d9897d0bf21e0438086b50dea1dcc1618081029233ec33386cf057e220a67dc7150d0216b41948327038e0f0c2df87991953229447288f491071e441f08c6b1a251bd669d86ed0dea345c65480d10eb2352422081390b2612ac43588dd110614dc27a878f0f1a16246aa4cd38dda1bd48dc86fd0c66199c50186cf04e21ecc4be8d170c421ad43ac8d3b1952034469187791a9204e42c990a1085a33ec06c808102820e2466950a19a76352422084f50a6e220c46e886b095934c60a080809a47348c29f808101b233ec2838d549a471e3c3c6842d19f603640408d550a8615fa68bcd01190a1de23fac8eb0fe9334e3c7878d0f2216241fa8c7f0322345a663c543010132160a58cc692fb1a0431085f90b5a0124027897d0ee6321467d8cd291a723cc46986e899f734ec698848f189d334e37f804b009e1bd428f89d31a9213dc6984c85809632124bec04d00961e3c3c687010dea1bb43bc836912fa3214669833b19f5334e0268cd292fb14944be896712e225843518d230a76258c264841b1a15348e4be89690ae241b2501c2710dfa46e425b8a0298d731ac52383c7147531ae1e483cb1511280e37a86ed236e1de436386210c6616e46a490a10102432c1c48c6b1406082c015841309ca348a3f5c8ed0fd5471603080a123872fdc3e851bd900e06a28dbc4b70d8e18cc8db90a1237946fe20590e6a36f46dc850c667009219cc85051b78f1e1e348db507f8ae62dea3d9c6fd0c6646e43c7878d0dea19cc33386ed0f661b3c83f8779235646f425b91b7810214fc8db50dd828604723eed0dd0fb946f62a191bb897602028d5c04921430134153507f8cce1ecc36786fd0c6646e4339907f07c642848d58389010246c606d82a8a3571e343c888b3176142861f1878d0e021bd43c8804b009a28e44c6836d07ce25e241ac8e5106941fe37e8633237246ac850907ea357199c3d991a9896e1b3a858c71d11ab239446a86e8a1430e243c6879107ea34726acc8dd11051f9e47587e694071e3433986670f2220361fa82a48f671bf431085f904e246e437a86ed101a1de45018d5902820e243c888b30f662e8a459cb2707ce2b7a3d9c5ad0f021bfc37a87b311662dda3d9c7390d46147c20a87b3222e1782459c7390d461ecc48288cf116644545b34d598c66188437a86ed0ef2280c2fc85ad0f021bfc16191b1010242c41f1804b1452147c35187391ab227e283fc9c90101342e39f84f910fa1782406c80d14071e345d8480d8dfa1dcc36386210c6617e413885ad237219c440685430a762ddc685873b0f021e44026898d1452280c3518d598f6646a44f14d0b8102037c242486990d22fde47687dc901b1e3c4068bf71412342a406cb910dfa18843c886f50e021e043b9880d1a1746e437e86c70c66340469d91bd195134060a68cc781c60202501c7010dea0f8c1f3836515bd2036025804d131a28a41b486a30e7225e44f183e708be1ecc48088f3111646aa37ec27123721bf437a86670dda1b2c3648777140608c4073880d198e020485f804f0be22fbc514480d901a331e01d803d1ab233042dd8d22901b039c37686f50eee280c4064bef9ab2334c2ee8d30901b199c37e86f5217e17c41188081009e1e343c0879113a2260c4d986a30e720afc8d8891d07c608e41e48cc707c20e144ae907f21e909c68dc86fd0dea199c3c886ed04e220345f786270d961b242e787770ba208c4073803d010242fc02785f11392260c4d98cc707920f1c48e81e5127d331e6858cc70bba34025f7d1b90cce2fbc85082310c661b2a8dcc6f50cce1bb431886c9234311543ba50a1901a09c48dc8b9b0f22344c85082c7234146e640682710ce6199c3c886cf1736344c85080e104fe468658f83c914a142864d489ad01012fbe40682710dea1bb43bb86330c62344c8508bef078e2e6a850c791163d2fbe38086ed152e0c9c5cd80390ce60f244d68a5101020b1c057c0af04fd203613887010dea1e443768a030c4e344c406877919f605241938c6b05ee2a5a406c6271736189c4064a038dea1bb43ba814f0eed203685083c7163d09c637a86ed04e21de45f7880d029a32a2406cbef0dda1bd413887770c6218cc8d08b9b1952280c33386cf1a7620340718081216201246988c4f091e27725f7c6ed0dea09c43bb86210c6218cc3bc91a117361e3c33391b923761b3c69d91bf0a762fba8dfc80d237e02048588a1f13e234c48e0c41b13b946fe06f91b4a37b16446a851bb8c6218cc501cd510f1e15cc25b8a02a3731bb437a82710ef2150c29f878f0f1a46da5f7cd510b2215cc5f751b78afe3552501ca0314020202851c061039e428c3e8427184e21dcc6a491a1173646dc8dc8ca91aa2138c0bb8c6aa373199c3678d490f1e35442c7857309662fba8dbc2710ee635248db817b1aa2138c63551b784e21b1c8dac671090946ce03084ad116f1f4c46e886a901b19c430dc03d006e120a138d1a10dea199c37686b50eb21b2c36487750462039c22a814f1ab246cc128827104d630e4660802f043646d430d88b711da20340e781b319a6)) (q (ReplayFast.packedGroup 6 0x29a08cc043023102ee02080ba83eb01140fa41f7808a07da0f9c04503e5075601981d483f301140fc441d808e107220fc047083d108602384208f5f1e143d745e38b5e178a451c8f311451f5e47f87d6913f23fc456487791fe21da419c8ff10651ffe47f87fe9023231440847e1918a1f82436c8c51171209e462882690bf231443647c591ba1f1240bc8dd102d1fe646e87f88fdb23743f6485391ba217a418c8531061208642988209007214c401487f913e21fa400c89f1001230646788c09177233c46648a591ca238a416c8e5105921ce472887290b32394452485190a2216244ac851117521be428886e90c32144430484f912a213a414c8951051206644a881890272254409485791da215a3e1c8eb0f85205647588148dd3236c37448c391b21ba23ecc8d70dd11f5e46886e88cb3230c32c40618fb201823e8c7d700c11f3e3e880608f8f1f3c030400f8f8e003a3e2c7c5001d48460e385c09093212442989092205483e1f48159074e1b9c3c283a90cae1b8c328910311172404479888b0ab944ce3c29132874b1e241d243ad8f120eb21d3c789074d0eae3c483aa8f2f1e0c3cb479f8f061e7a3cec7830f3915663c385588abb1e1c2ae45558f0e15522abc7870aad156e3c3855a8b7f16b42df45c18b5a17028fac04f23e947c602491f0a3d316d48f450dd80964372637c78d18dd334e3c68cd2a2cf01248b34cc18b66330289dc6992275478634591e084e31e2c1385197809e465a1dec7910779467611f919ca2631e3489851478f1a451a8a8c6b322a1450e3c69142a1ab012c86a50ed809a43b2875c03921d5438602790e0a25b012c896510f8f16443a906c6a72221436e3c790daa1af1e4486b50c984464322859c2292165082e026820a8857013c215442f809e10ba214c04f0851109e0278426885b013c21647bd8f1a1ef23ddc78d0f751efe3c687be8f731e343dc47c18f1a1f02823c78d208d07a601d81e88ad31e3c2b445678f1e159a1e0c791078115b63c7856c8acb1e3c2b2456b8f1e15aa3d2c78b0f4907162db81c4880b16d420245f78b6617da08fc04b023d04860258120824b012c09241238096048a05ec0490179043e01c810e823b012c08e45d18b6217422eac5b10ba917d62d985f48be716cc2f945f18b6617c22f7c5b30bdd079e01d81e683df00ec0f741eb807607aa0f6c03b03d9104e01e841287731e441dc43bb8f220eea1dfc791077d41963c190648ba716c42e945d78b62175a3d3c78b0f4d1e8e3c587a28f431e2c3d051f7809247da8f7c78323dd3bbe01d8eee92fb1a1c4be51cd8d1a47328b2c78f22c9415601e9054a4170f240ac909520a5482612e82591af51f0e3e1800ea40f034c37e5205822e2dca37ec4350df9480e04b8676a40310ac2da84010e11093e337824f049a1c248ffc4cd099e00b28fecf351fea164c7fb51fb8cde19b404e9112a3f31a8c2f151f781b647c28fac3ff085147ce37786f70ee947c604b80bc850b0a1c1428364a3b316cc10491d8a3df1e1c3c48b4aa3db1c8c2d885d10eee08b48eb51cf8e46189c3ba506b8d06072c1314f3f8712473a2e7c72320d6173a78ac7490a3a1bc43bc477f9e7e16ec78a477d8efa1bac3bf51eb998e16aa8f4c44b08a21012663c541198d479e0a181410ef1479637d86f323af1dd43bb814f071d473e1c380809c6f2e8c20d8b769c6b38dc6d1848f1c693bbe034801d03d53ba6025804d06d937766ee8e93032a3ba274cceef1d3206546f2483f8f0620fa8b5d051114143be0e58f8091e345ac47847ad8f061eb284dc13321cd3e2e37885050ef13a862d688a1105616fc17e85f906de1dda74fc7150d0216b43c188a1105623bc2e0830109ce1e7a655c7150d021e663c1879891fb16cc8ec4063938a1e0c01e897d04e2473403189a91276246c34087152372256c8ee898104720f2447e8c6f139a20fc87a4c6f8e8a334a47ec2d3239a246c1e48239007a25f44d487150d021e0c1f191d680c747344e2803d12fa00ec17789a912360f2c0e591cf00c627343e6c745224d018e0318271138a00f44be89a9239a246c0e58f8b12b600ec1f58f8080c701bc177807104e2271401e897d1352473448d81cb1f160e3c4ad86810e3201b40098063007601cc08e88fd0f9a16cc6578c6f21360cec65548fd802601bc031811d12b616b40368017007601c403987470e9226c484d842b132e1a8c08b8e9f1d4242442ee8905116e16fa3e6c271138a00f44be89a9239a246c0e58f8b12b60f2c34087190f0643bc4d886a321221f3447e4f8b849200ec17183ed078205944ce8f8b23c2268a7c5c5711f1520be417881f919e207a877c6ad0c4217c414590eea3c73dfc72f82f91f91478601b803d096612228efc45f20ad47761e991db807200ec39290768f371e0c3cd51d98c421d1c66050ef8c421aa436547ad8f3243bc3d64863919e218a8ebc3a5107f1f3441f51d58a061c228e9c2ed0e1146e639291b8a3a30bf4453c8a7119e20ba8e7c3e11efd473601b803b057e472e11f827ca3932294472881ca38f19ac36751c388824282844d0890dd146e601c803b05b60e1419451b7839632c2850d1c300c1352603091c3014d348e356824907da0ab2669c6ab0f75330635485f09113222447f88970b2930e63a4853b0ee925f62d8897c9407) (q (ReplayFast.packedGroup 6 0x51c1954ccb9a4e332c2ee8d42a7130d3c0915387869e05041cb53858d0a4e0e38b879895831c4438f8ac0a70349643cd537f8e7244a488b87b2a6fb01f41cb5107888e441a9bdc8a512054de60d981cca6ef09b40f45375882611fa532c6810d0a29929b9c73d26210b463c882e320e1072616881c906014d861719360a6e304fc09147f782121fac3fb4ddb832a376a9b7c2e306cd4db62d7927aa6af149c9ab8548a633092498c536b84361f529b4c3f10492449c37d83c0a6cf1c343cd536589824bfa919c71724654d8e2938596a6c30fb49afc24907812ac65588c0b039629c29aec7310f5d23fe1f888fea6671d2c999535b84120db29acc0f9023d4d5e2cb8877112d4d5637093538c9e1552917c385245d4d4612183d507714d3e3d887af0c821b543cb534d8ea20fbc3dd534b87d22c8a9a4c2e30e114cce3929332a673224c448917f120e4ce29a3c1c70b7d4d1622c863ea687072c38e85bea6830fac466533f859a235299ec65707594cee0ac9320a6730fa43d887af0ca21b8c1d6522f85b648ba99bc7170f35213e39487a2879f0f3c427800e91bb1d4435988dca66b1ccc46a5333870a1de2998c2db070a0c92997c23f04fd4cb611f82a8a6571cac3845329847e19da993c0c9014d4c960ac83aaa647072c17e53218986155a98fc1e506554c761e9931b85ba4aca98cc3d321ad4bbe1e992eea62f0b7412790d6a62b0ecc3845313904a20e41bf52378e5648da988c79721f61eba987c72b20e54c363298554a5e71c6434292f2a617023c01653098d0a1e5a983c7470bed4c1635192f112064242981c2cd0e324bc2980c6a721214bfe08b92fd8a5213ea97dc117083613fa97cc13d02394bde0f285d0a5eb1d4c2f852f387961e7a978c5af0e822352977c2dd07754bb60ac83ad0cae45c2975c239079245ea75ec189031a3af2974c6430f2d4b9e3eb88eea5cb01fc03d854ea5c749ec27d52e1822e1d0c2a4c4c10a914b7e33a827ea5bb045c3a19152a5b70b4c1d352d98286048a96bc2fd106320c437452d58bf2174247fc6b3049223fa969c16507e94b460a6854f00f206ba967c14b072d4b360f288cea5970b74193524f87aa493a13ac2750ced4b2609f811ca4cf130493352c78d26175a962c69108254b0e3238796a583059482752bf88d24a6295ec16520dd4aee11c82cf07554ae61ef87a2a56f090c1dc52b585ba1c22959c249077d0bce43988a511aa13b41798762a5631bd425452af8e621c3482c52ad92024aae3e48796a5531a0438a8796a54f090c86b52a583b209ea946c4c325194a8e0a58080a54311a42b2529f8e2e1cec293929da526165a94dc74d0d5e1ee294cc699016a121294bc71f11a94a3638b857320b33e2c82c855512024a32895d12b09f54a56429886aa527226444b87c920a24a463cb86410f554a3e8288555251b193c3d5528b916e16f2944c5f9082a17ba943c8910aad4a1687d8798a5071ac42f75281837a079a93ec2cf078e49f293fc3f9084d484e90988f8a4fb1e648bb83a6a4f721fc46152618e1a1cd4923852920ae105444692610bdd49e6357874d089611642f752778d5e1d342fb85ef045218fa93ac1ad0b5549ce340906ca4e30624760526f9e9e3d242478de890af215c206526d91f21e5a935c7750e4a0e3a934c85100c1499e29484f8a4cb1a3c39387a0a4c738cc3af889f913e237a930c8a50bf21d7a2e7c62d0b9d497e348841120e549763c283e9059e440c4698900a4b70dbc192522b8d1e48aa92cc7c911c1495e0a0811ca4ab1c849055253846a18e2928c70f0bfa1d82927c243077d45e67c59178a49b0f4c1df48b584620e3a432c45f099222bc45a912110ca21fc2ae849b032a13fa925d12120ad492615482ab048e082a923c4c90a52415c922c4f910f62232921c8290fa1490690c8902a47f09241dc523d87d22124907523b859e0e9a750c1cb1d413d4678d85dd1ea148e63e88829057148de0f28324a46b43c43cf52338d0a1e7a918c221042623927c5d1210f923e2a917c725064d48b608c87f50f8d48ae3939072a453024c8b35227812602f2912c6b324471d143dc52218d66450a90fc6b30f7d487616783aca43743c43cb5219859e235290bc52f0ade165290ac18b0b31484e3e58594a0eb15d483a520b8d2a1e82903cde9032236fa8fcc22b03dd467e3908776a33708cc31c51998986465622f8554a32713ac439888ca31b03e408e51858e2214bc3af51738aee132c2b251458a561d7a897c87b09f144962b98f8aa22b3e7c2ee9024a20f0fe421550f78a521d7a750c71d1d41433602392068dfb011c37e4d49805e352267dc78319f542a63c79192a11b1e248cc508b8f064232840c2392415342e2d78d0aa0d30f948c650499dd246527c5c78323351916322908a8b9f16c42e74e338e7e4452642c78f228923fe3c6910691e7013c82448ed8f1241a2475c3e7210123962d791f891c71be47c548dd8f1a44923d9c5af0f65236e1188c8491b300cc8c248d78f12467a468c78722e50cb60a0832c919f1a6487b48cd8f0a44ba462c16b1c6522e628090cc915b08b485443a98f120ea22dec5ad0b79042601881088bc316bc2f041d38066074a0e7c033039d074601981d0839b00cc0e6440d806a1032052c02f0149028601780a0814700bc05140a7805e) (ReplayFast.packedGroup 6 0xafc36554a5846a0e3aa51c0f30122444aa50c5b10b66527e03e807b0c714fee449917f074d4bde22b86c72403039c25e514f87be1c9c3d1505582c6057c0164a238d3e1cc4881494f8e564bda190c043064236fa2f6c7d1107a42ea2eac65b0cc60aa21b0c0f102390c860228def008e382c1b085ed06a637dc2ea87250e56253c7098a23089a111c70e83211c11288e3958725008a37bc0238e0b128e38248a78e1d0643288c6f584e5064236a24a7c1430a1e112c2a545d5808a37bc2f683531bee0d840238e0b21d636a44a78e130286143c225854b20aa1c8c3b78e0921be175470e494fa1d636a40238e0b09ca382422390eb1b520d840238e0b20aa0fe44a385c7129e38728a7c229229d288e3ae85bb1445251e1fc84128bdb011c705949f008e382c2f68e13128e01f422381211c1203c42728da8928f17b470980471c1601146f790b31c3a251c090813d1b52138c70b494786c200a40788da92402253c3958413128d253e1b080451bde4fec6fb875d129e139417c8e091bd617342095201808e382c82a894789ca38222f6c0471c1601146f790b31c3a0d840a1844b0242152c078872520aa1dc43918da91c1237dc86f85d59bd60be42dd894686c301146f780471c16313c62685d50286143c225854b06c2048401494070bda10aa1b0c04b06c20d6c1a987770bd248022eac5d5008e382ca4fc5151c3552763f581088bab01146f780471c1617542f68209189a313c4f7d4070249175670980451bde011c7058c4f189a441c704949d293e42748598deb0baa38742dd89ef0a52288aa4fc36106b61c24200842ea93b527c859949d02821df2a4fc36106a61de2a4ec1212166009c3be949b844e082a875c13d21d552660dc81e6a92f0ba412683b8a92b175c1179072a9271a4420785d6a9231a6414054318e1e50c2a47c0df01ce120aa46c68b096e0374242548b8d8a1b0433b548988d215a2a43c73d2205507ea0f88dea90b072c7c65483845a07baa40c6a90c421b22a3fc5710a5e45e2a3ec8df0ec51b4e39d84c90da551ee3429059a50a1eaa369c57120b11b46369865b0da151e6345947789661b22719c5af1c6551d609f811ea8e71c1c2b0904d078151c63cb946fa1e24652444c889232941f683e9216a8db1e5c92c875ea8d70b343a187d6a42b127c22f86a10cfa15c43cb88f711de23e443191350f96125c90a8558a4db224433e926c839f086c0e754698afa1f02931c6a10b5e180c93154678282048aa32c8f711761ae2827c561209d46f63c091bca6931d2c9a454638c161d7aa30d0fb2265517e2b9906ca6931e449a4545d8aee436aa2dc5772541208e06582b501422fdc4115459a85e1d7a44fc75f113e1782a2bd1030ca20e9226dc82d114a235417f84db0ec5515645288caa8a71d4c2f7545185c60ee2a27c61d0d521b22a26c6ab2285512e46087d8a89315e43dc5447845e07baa22c61f0ef5510e20d8d0aa8831e343a8943f85b61c22a1ec239074950ee2fc82af0d75504e34f87310c16504c8815439880e121a0cec3eb0339496e4828903116e22942df8761038e496aa1bc6fb0649508ea118904a86b228c464539ba736240aa19c60b0b7e50bc3b054318c1616f2a17c8a311c14d1e45b9346a85b0534a15c0e5035d50a68289102a84f0b840858326a84b1a4423f848720e60384317862d0101508e45d86baa59b090c96654218e960e14869541fa0a21eaaa0ec719078e1e62a0dc407242150662ee9042a82f0594a0ac4cb20dd4bde34992f6a62f1e4498b5413a2121ae2a08c575281f1c5c3cb4a6da81a050c08f90dd0a0a0d64a054a6994d215bc2ba8a6c94eb18cc031808094d329a42b98a74a81b03ec07e940b8ede1dac38454098242501e07e80fb0e114f160a193c4a80b196c3348482a60f18e4983863e891312243308480a8070b7c172838ea8030ba412683be8fe304241bc883d0fe14ffe2ee81f4a7fb1a4c2e853fb8282089c1a98394a7f300bc06687c6a7ef198c33a8484a7eb0c5408753f38d0e18ea9f8c72b0bad4fbe22685e90851428e02380431d9920a635787c0856f1f4441482b6839f011401981b3214607d440a880b0f8e18340e753ed8c7a4fae03d854ca4d7115c22a807f00fa49ac1cb53e980ea153288ad115207d4f9e07084bc8017002c0f953e58cb619a424253e38d324ca29f0c14d0a994f7e35b9044a14700cc30285fb21454f7603f80770979443633e910ca74b0b6c9d253db8eaa1ac410485f0a7b3198433a827aa7af1a5c42753d588e611ec33b436b843200cc021812d0fa90d8e1b586fb06c5170e2e18412a7a745f43ec53d18ff204629e7c0ff0e114f360148426a79706f40f553c98b9207aa9e3c5cb0c7d4f16287811ea7870d541a587088fc7204c3f153c18b96104a9dfc515084d4ef640a880aa7770fe4883861f08254ee604280baa76f171c20953b5811e035405e53b38e0a1bdc1b453b18dbe1b949d7d103275b418c1d253ab84fe0a049d4c22b03d544368868796a74f0c9c195822d03d14e963a58364a7471c5c2ba879aa743038c84f515b807a456a9cfcc6b153e4e7652c83c5164d2fc65d185750ae62fc29cdc8a50ec14e6643f88e8a72f295c1e48b24a72b190488153938fae237a9c8cca90b794e3e37183a49c7700c401a80331c754e362208d36a717)))) (q (q (ReplayFast.packedGroup 6 0x568633895a0a55b19f4956559d8cfa5672052c20f01490c660a38318a9a71974a6951798ade45e23f8c1330fe1498e39f9262a48f1cd492352ff8e864bfa982c7852609093e3c8824e90931cf4424549387b2524aa83c7912a0d55463989550a7db11649f653b18c964ec29b2c74326c9568e16995a2a90f1a7ca4354f9826653e2995c5b12655536610794d8a7ff08549ff52cd87a64b329ddc45327753e2e2b98f8aa4a31ccc928558f81be563aa99c22f2a6555f6117957c909f0f7442753c9845e4f22a84c14d2a11544609e9510a9f71674a7d53c7845e4f1a9bcc20f26f150c633d9430a29f1a3c8a753f5828e4fd29d2c385274938ce3528e32a89f1a1ca2753bf88924efa9dbc453276d4ee606093b8a6ef08ac9bb538982824e22918c7392461239639c88e48f671ce43d948b987fa22e2190c0410641251e223894690531d3441455a5889247d2138c65f04e1438622390e0a19300ec864484987ce212487a55a384720f9c1d255a1a79e026c0b352ada55a521aab6c2e12ad9567e88e918f02ba0efaaced285290d464605a85b108d242a4243867702be058c2079190a65f0afc997559b87be1e9aaccc745228d565e84183a4a9271cac0f288cf29260914120802d05c2042c1955595a3160eaa9d7c6410c924ebaac9c7550bed564622c854ea2bb412c104915ca34f08c48d3558f845609b4164558daa82104aac5c44101a61f1aac4c4550a9554ce2299532ab0f010c0978780a61f079c98781e8ab0b01fc03c86ad0591560e39185d08013002405d520384960a7c901558181b6489aabfc53b0a3555f62e581eaaaf704ec3c055798d1a1b323eec7dd035155de93b8634aaeb007c209557383d200ac9e055718cb619ac13d556f829a03948ad4c598466316204cc09b013219daab6c2df005955ae3458676a56b1e4495a5569a49e3c5cab3c16102ba444a9f4c6f10df21de236fc44908511b763c686b30f721bdc33b42ab80f24fa2151c2ab0cd60a8a32cc6df0dba1962ab2c61f27b5558e3d287210e522a72ab0c9090f61200e2b4856b0996161a0cec19d10062424848555f83b60712aaed2c50909120624084850d22251aaadc2e3247d556606b9226aaaf132c2be8564aaab1cfc2949262aaa71a2c11986c722b611faaa8c70d20b1342e20d85fd1a15553e86a94eb0e11553628a811eaa9705041a7811c910b1f544428536aa932fdca9355478d0e17429e7c101279d550e0429542aa8b01ec03b81aeaa87030405155418d221742a9fc1b303e554f601a843b0fa954ee2258080aa731db43b890d8aa6f16840d7553588960534283859f0a8d428604380cd214254a23f1c0db01790a0e22c87e284f309e433182828fc705343f155338b9618eaa98c14f072d542e0a7950aaa5f114c209552d829e1dcc22c854aa93b1134213485da93a2172995c2db265554ae2288546aa5303340515527810e028aa92c2350101548e0a680d7035d548606e81aeaa3f089c1c7551d81ae02f2a8dc6270d0e1b2aa8cd407023d545e1ac835f0e1154560a1811eaa27112c213551181e2047aa87c35106921c22a86c7510f79542e11a8398aa1311542d1854caa0f1c9416e90ceaa0b004c00d8080837b06f41765503802200640404317862e0c14384550180ea01e42a754ffa80e53d218cc10f060e0c6438454fd8a164f5a3fcc0e90fda1fe4084811905de0cbc17654fb88aa050c2858546a783114c9e05499844652629ebc14326b11f8e01b80dd01010f6e3868798852b0f6c9eb428985120a5433b40a5814a1f8c9bc54f981d60be408454f7889a17a48fa53c788a64f1aa7ac1430a16047aa79c04529e31f4441e8378a9df00ac013841300fa043aa76c07900ee104c01581eaa9d7144c07e811ea9d303e486e508780f2421a0e8c20f03660742a73c235045a1742a72c4bd24ff1a2c243508f888e49fa62cc0e7211d22be62c85dd18c1228e45188aea9c7024c88954e1809601349d94889898622223e9c7d316520f9457047d387d21f4aa6fcb1d07ce2b5262dcc57195e33a417d8c5a988b030c62252b98d2e1bbc95c54dd85ee04cc08454db8c062e52a6cc2fb26f1535e01d80370501534e33787050b6216dc377827f04f6528ca6954d5810e02829d4c5b10b6e4ea2a69c32703d5315ea698c5d05ea315aa69c2f705f232c29c5c39127160e5a65ac035006632d2619c0c901a230ca667c3152951330e6618cdf0422333a661c21f042a330aa68c6c724a5533e46088450755533603b80750731532e03e807f0731504e35b8cdc957719eca094ab78bf62e82559cab7156617ec55d54c98b6216cc11a863b00fa0e62a54c5b10b6e52a2604d4c91812182c60754c98bfa180c60554c7a10620aa64ec5bb19395316023804318ed530e37b87030b6616d4214851e99f3355c6a3875d19f1530622c863aa97f52fc2c985911a7d52fe69a858f1a6552f632b855aa97716c42db822f03d552e669084e51a8d52de2648556a96b16c42da8412a967351c69c8593194d528e01c94a2a96311549f484bc99df113c2094a198b6216cc03580690c71285e65785bb19dd28462d885b31426283c2fd8a18941b16c42d98a0d142217ec50b5243a4860ad2a57d0df054952b631886c8a3431bdc3778457234152ae40a87c6a95308b40f54d419a56350427b8c7ca94f) (ReplayFast.packedGroup 6 0x23d2b77c6952dcd5bb62b996eba436477ab74c4b108255b9e1eb87a6adcb15f48a156e38ea21eeab70c3d514d15b7e37288d2adbb0f64b6a566188d241bc8b284d109a6598433b461b80e600f401b806d29ca186ab6dd18b26415b6616e96d787a65b2ab6ac2bf2da708fc89c4a7b822229ea96ac3d905ba090cab488cf03b2567a869c1c70e4e4b5253dc36f21a529de53b85fd14f541f624f907d2d915b461eb955aad9f05340d756cd847e233a31fd59108b218fab65c3f1247d5b262b79198ad8f0b6c0868383064d5b1635785eead871cd49c990f6a6531a5c95c9328ad8300f401d85d68a331d3c28c56bf89a641bab5ec4b3257d4bf626092fcad7706e413e56b989665ade34596b588d21212b59c5f921ed5ac60b2931cad5f05941e98182ad5b1d7c27085bcad5716bc352845f11815aa608d84cf02055a9e30e93daa66b16bc99a56a58a525a8e87b968dad1a13aa127c757049d58862429621090d422e169871721155a863a4872505ba093c926569faada1c22b4ec7170f065a6e26096408dcb195437283a4a1171304845543b840a50eab4cc74b0e4a0e143bd56978b761032b4ac037007205fab49c573264115662b98558a49b0b74926569188861e02b47c6f10ad55a362fc840720e55a2e21e8884ad131d1c2f75687826613b2b42c6f30df61deab41c81703ed422e3a1908aad031d7c26c9430acff17e49ed567d809a013c2fb567b8cea09f2b08c69d2c2158de2619636acf31cdc16684daacef0594adf486990d2129ab3ac3d5258159ce34e86030e66178ab38c3d3258159be0b2945cacb70b34b2d566d8d2241cab35c0eb021113c6018803509e159a630187330ec157c61f795f0accf0564b0a56658d421aeab20c5af2c814f6617293d8acc700a401591d2acc3092c123802ca6631c94998565f8d0616f2b2ec3d9016a4fdc89c55eb8b5a57aab2dc711105a229426d82ff0ec6138c67856598b5e1a94460565789961c22b2ac6a52245594e173802ca1ef1c4487b45f58eaa17d2b28c657075157fe38895fea873116ca1c564f88261222b26c20906c9592e3aa820906d1578e9ed95e32095592634a884ea1ef1cd487b564780fa18fe03d863ea86719fc0e5860b286616fc37191d0ac8b50c4a1ad4350d71590e421855b0ca6235267accf528f9590639f88d4ac7f07c41b78364ac6b02d47279634801f204c007563d8bf2253ab1dc6af0e9a17c2b1cc0f3021d3f4e3c4888d112623548bf86550759136e38884da90cb106c4328e329c9f0f640d5810d2c2d392e7278e4b1fa558de22f855aac6b1a6433593e52922535c0ef9098ac67198433a8280ac63071ca19562f880e1222b16d3b5030558ae1238205038958a6af68166ac4f00ec01b8278ac4b059c0798186a08f1acc1f99046ac4715e4a4452fd8e6a4bf2b10c4af0825587e0148166ac3b4f3c0b3531f8e564c7ab0dc2052c3542d634590b4a67f1cdc99f561b8ea63302b0cc1d905013f4607c954a9c9f3f4c27184e71fa1392e72584e11c9d585e05a8186a54f0f4495356158986117c2ae561380ee01d41cb56118c061aea833c72b20cd583e23a847d0ced4d7e1f8935ea86719eca19560d8cf6182ca1894350d75582eaa5811d021a0c9ab04c65b2c0f19a423f4fbf84620e5a724ce4909ce138c7df8fc32c0b11442095603880e11fa798c61f1d6f1d1c2f84dfb9bf63cc40c78eb6a0cf1a4483990670ba1556e1f6955aac03018443784a6aa831c8c30f9540abff1cd42948762abfb17e40e385d0abf7052408755f9809e109401655f7893a12229adc75526b533d667a8cf10fad3f4e7ed8e5109ca3f4a201c40309a945068a086750ad157d615291670559434686890dd0a4557ce10182a6abe351443359046abd757ac47055ef8d4a106c43285e4abdb009426a55eb8f0e130c46955e9872e0ca2af3c7112aa9419e0ee9066a92b175ca4a81e6abcb448c46353478c161c3c33d942314460abc482934704f5578e11a844d0c7d578634686cea86f1baca1b52a584824a92aefc8b7117616fc12c86baabbb0b6c0ec93d8abb70824ad6836d06ca00a4aecc141023d575e104875527b60d942fc836f0ec150ee35882a5287617c2aeac24921ad574e0c58dfea5b70b4c0ac84c921124b6aae8c57b2441573e35682bf0d1a1b2c13d85f92b9b071c9c553d9848e080c0e25197a7b6412c2269197218215aa9c5c6810e2a16fa0fdc56704820b7c0ec81c507e60a2c0fd93d92b7a1594378938a8acf571c82a85670ad2134cae5c46f0059572610381c4ab8f13442368564ab8b11a405a8699090d570e01d8071007201bc8568322ab834e2c19255bf85ba493aa0dc4b3016a4fdc244941b119d426625a9098ab7b56f43838564ab7b15a42b286f109a20c940ec9054ab771e648bb917aab73090c13d55b78c164e6e9cd8a22ab6b1a2466986eb0f45533e3c494cea8471a7c33d8a230c16508aad9c7450f7545d635893db041217e48ba55b1a376565e47786512b2d56be11f868d0ced42360ac87b10f5e194432786e1211956b6825949d27b556ae3cc90fb268156a638e860b2b4d516e265945aa7571a649d54c858f4e198464252858d061c7430595a7285e4d0a8ddd285220512e625c91baa87b0b3c1e2943cab4f0dcc39b87608ff304a43fc4a758c6229d2a12c7232849)) (q (ReplayFast.packedGroup 6 0x49ec68ac3d720f1126e93d80b715aa1cdc3888b1d0f120b4c68a8b9307ce126c5c68a232aaa346c4818b89114a422446a449b9a2a2e4c920927b0d122c7405b8ad507ce1cdc3889103120622947e583e705a61e2437488d5078616b424d574ba0c60eb2844c68f1f9749ec05b8ad50e6e1c443ac884f152a0e441b9876309ae3f2a68acb1d016e2b5439b87110ca62decb7c87890eb2151468a8b6c8ca70f94169878909860564bb9855d0cae194c84488eca67f0dcc7f1527b972202dc56a873724f62e4c9468b7b267e1d641f59763152a0e44ad8c3731f9d4e563c188d311aa240447a9394a67f49ec5c88b93016e2b5458e83e72e9a0b4c39b89a513461c448c3928d12022dec83084cb25d656c4527949308d241bc5c492992aaa5604ba5527ba67e2db405b8ad509822e4493d8b7b1f165dd643c92fea4f749ec58e933f16da130405b8ad525fe5bae43b88df016e2b54bb195ff06e62a5293dd33f16da1d642a28b910f06345605b8ad505a614a426087370e220f9497f8d1524f54cfe5c88783016e2b5439b87110e9e1ef45af857d16f615cc26191df111a224447c9773163a5bac3cb92a70c864cfc54a577387ca0b4c0ac8fd2aee3180c2f0576f8e624522888d07b22215c663c387ab12065c6448056c38e221304b61576b8b6618d46ab5769a1920da2b97d1c920d55a9626096a4ae470b3c18056a38fae21c446f96a2914f072c9a188a70601531e167823903960eaca638300a6570fa4a1e42d189960b42178c60b0cf61cc438889051206555445b88a50b7e0bc43b040b7a65602dcb778b1ca4330f5cb9140b7a43202dcb97869f26561cc49328b892ed60f74bb4576d87d2440abb5d26517121a7c39887a50e525da654a82cf2aaa1eaab97cb8d265602dc3988689109e2a54167972f07860f7cbb48239149d5cbe344884f152a1e8c37586f107d21ebc4809061287a5cbc527576987d20e948bf89090f5d5bf646a888d0aa9555630585ad0e621e143888905120622dc452968111a948665bd932b098602dc3988711243149063538b5ea4331e141f4924107860f74907923d152a210c3259218a4831e143d290930e522e2454a85ad24821eba9ccd083114102de05b8b92a2bb49945c440b787e602da461c4cb2541126e8498b88816f1d449958cd32da22c7405b8b6d098214a439a955520964f6c20a9398816f1e2435990470ea2334c5c6871128d22d7c5bd845f2cce130c35089a51346223c43188c30e662e2c104904b22ba1054212849b2ca602dc12582ac9187223c45d8891111a268cbb482cb05ca0b9c46193350c862e2c82596fd22e95da644688a5111e45f4aeb8b8b2ce658fcb34576792024184a1e57658c3a1b2aba4c6ad0f1e1a2cb30505382b215cc829884722fe224447d879f0c8e1562995cb912e920fb49955763934a268cb38532b91ba4cac5c987310e2256c2ba1c1150fe156c658e95b115294d1e335827ea65723743ac932b09ea14a42a2858720794cae46e97432e922e4c398976312021f245c983e30f1e2c745b6973f09961d5c527932b07b25b7411f869917124d1c5c65763aea22d7abb0c68720e55d7e346827caebb080c1b2575b8d4e1a14aa85395a72a1e5aba6c7590a8a5d6c5b65749ae865d5cba697490eb2151458e8b6d07d25d6e2949008aeb357e4202c40f0809572eae395cb0ac95d36ba1974d2eaf05949b0575582c611bc2b65753840657d2ba8c6a70f555d3e2fe88e4ae9b5d0cba4875709961e3c58e8b5f08d241bc0a983e92266431c4208905149e0f1c45b95c525322a54203958126562e24a18974ba33a2e32ba4c8dd172559562d79654ae8f19ac89c57458bfa4d0a2f2c6a30bc94b0e89087c925861562ad8c3e9078e0b3c9d795b128395d0e46e8b7b2e0a2e4ab75c71116f62d7c52785730d0a5baa90dc68524354a2639a8529098221ec45284f9251243da9ccc5f9273213e2681c711098214a439a8d0311a95d06234973f149e571494c844f296a5bdab9fc3c92709491e20d9246ae7b0b3c973941cae7743c4b495399a73243daaaac711171a2db45c5955516bd5ce633d88c0ae6f420c99257358302061c0488166ae6715f4823565385ca594ab97c6970f1e08fc35682bf265246ac13d827f2e5e437c9da82a6ae5f4ae434b878f0e4e076c38482e72e5d5cc648188cc83f715f41ec823f057e47348d581faab9f08fcae7572f8cea11b423794d70059174639385d0ae5b5be4b7283b12e4b19a4b92572b8e9e15f48a35729adf242f4b7257278d121e82b4ad17711ad0c2618487088dcb06bcb4a4393a0c21b941c957238f4a1bc43799722ae4b132c2be856cae4705941df97218cea15aab8fc03b00720caab8ed679108551a63a79468ae37056499c85569ce339c481d84e520395c6646a9717a2424c32374c7850dd15c5620a904aadbf1e2483096deae27414451157118c1650c4270875ea85350a4477570f8f1e1ab485b54579086515a374d3b10dd223548bf94579206515a9d8c65527615c361e9955aae17056499c9666ae131ab489f57079fee3fbc2728e5eae0b1cc49465703810a030405055af8d5a56bab80c44d0a355bfe3788522adfb092cafc56fb8f1a1acc89f555788d2555ab7cc74f0afa1ef2b7bc78d0d6642dab7acf531c26063c76b56f38aca1be43e056f189b6) (q (ReplayFast.packedGroup 6 0x1a0495495550aea2e04a0d8b7a8f2b0794424870d120a22ec45b83750e6e1e3c23495c5257e4e54203849d089e1e54a5a841309a25d2c11b8651119e44e40e382af2916170435f8b9683cb1c3448188a507ce1cdc169894f0bf21d841b781e506ee24c20f2c3750e6e0792498c72b0d265b044d0949283cb079491b870708d224c44674aab879e21241e3870d120a22ec1ba83e70e6e0b4c49d893f06ee2a4c3c78469257e1a64bdc9395093a46443ca85750cd61a6c05b913928b612cc15786bf15554cf6830912126790f3e1e795a38e6e1c4432943cf879e5c945bb43cf970a0f3c1f3839b065e1ea45c8857707ea403a1e7c3cf0b165e4c5bb54a79fc63f642c88f2e879f5f141e78b84925f1a3435694a6879f240483083e705a60f3c11c95a3075a27144e48ba902a65d221e7c78905a6240c38787370b5a235425f87a906ea0f9c1cd832f07ea3facad882ef08d24034ba5892f047a08ec26384c5079e5b745d457c78d5a1b2aad8c759065e0e44ad88a9eaf8b2e1448188a50e6e132c234974b04722e6c39b852f230a17e438887370ec629641b9894f153d5f0e2fc9184af83127c35f57bf8d3e1ae2bdec78f0b661ac485b539587ce0b4c9ca84bf2e96192498857bb8aea40eabdcc0b508d24afcae2844f082600ac1fe93ab126308dcba5492f9446240c4528abb0b1a518a1e7c92f079d0d1e0228043068d0f3e49883cea67b4cf42ae57b787922122ad1c70f07ce288c4809061120a1a7c33f95a2af6b19a424357b38e1e0b4c1b981cb287a0f14bc68842ab4f1c4cad357b18f1208e433f88c0ab475e3cad154638e1e518abc9c0b70a5e1c4439b875905a61e2427a84c10a8a5e4c8c357af8a96581e34584b308b21144b039478af5747dc153508da41e418c84657a5847e1ab415f82a4af4345fc484884711221324881864f0ab9515ebce8b66a7631ab415348498e6e1c3487a4375af4a0f0c38897a107ce1cdc16989c3138e1ba4a2b93af2762131c26288a5153e5ebcbd58ba90d3e288caaa8849120a2e6c11e823b11760dd44a757ab87861c44bd097a50e6e0f9c16997af28ae229435697ab093614bc3af85f90d1a529abd7c3c314b208e442497ad8d4e2d9abd5d7a507861c44bd0873705a60f9c37484c3170a1304bd4d45b16ed5e961ee97a4af4f14bc24d57a587864ec41ef83c3147608e442486a7151d5e8e24f8594954b1a9c552576384725d8abd0c73721e95e763539102a1eb0b4c1f393af0f3243d4bcc578b847e0a9abb1c69f10915d6633086690d955cc63a986b10be109be2d395890b51099e133826f0ced562e35d86b92b161d7a5f2c0f32bf517ce35485f28c47188c3a986a9084617ba55ec4b30b512aae1f382d30f0a1cdc3888aab157a2f941b984c12bfe238446f88d320a2192c8814aab87ce5e2c555572587d65cc2b75d1ff223a5d6401656a5815611ac24255bd8ce60aa2961c691223a4b0c0164aabae622aaa961c40f08fd02de05b849b15a9490638896a4a2bb11a4ade43a18f924b0c1d0879a9a070f5c849449b9a065bbcbce83c317221c4424d8b7b0ae645743cd449ba4822e4c681849b2f3a0ec4b758b6d2e4a5b92b75cd032dd64d92920cb910e6e49049468b7aa483126c39b83e324825e741e18b910f06340c05b875912065d8c54a83912cb54576477913522b95e76bd0979d17255e86bd08b90a483490488157a19a0626944d18737251a4b045bd579fa72656a2bcecd0307e2126a8aed1df16bd340ebce83c31a062c74169849b07c61c441ef83dd149e2a541b9943d108620b417e81cb22b95e768878d02af370e44bce943c9a072e4458e873709360f8c388979f1a060f0c24d80b72f362c74169873707c61c44b948b6d09825b7c43c93649a072e4458e873709360f8c3888d032f3f2dec26185732979340e24d80b7217a2e44bcd878d163a1d64b94854516da14a46818a4f1a8e42da681c2d30f120f249758d0310855e76b2d8842ae3b0dcc3c496790c92190cb8e917aaf37126c05b83f4af334ebc8dd437789860dda87ac8ef0ca2420c87a4105820a0c8aa29c6b128a55df6bbe87a0af071aa43a9861d0bdd5dce16983acae231c44b88564380365e0aa5ec2d30f0e0564bb9964329795e5e34686caa85350a41d2576587924baca14d1770f3d4e6e354976486ef15cc9ca43758bf21f0c9cd875f0d721aec1bb83752b154e569ca86430c9650a43cb57958cd20a9abc9c9032f23351446a5731a6ca21ecb9856798f061c441b983c7283a56ec47a86552cf1516633e87830e221e5cbc088f711ea22dc4529458ac8b182cb225747ae8e4642acec69f2b395afe092912d2d7d5e3e30595deaf1b20b417e578b878e4ec230dc68b0c355e263549288af0f57e42fb565b8e6e0dccb2d57858cfa1e5abc1c067021d5e062d692e725515dfe2a7851ead4714a438896a2aecf5d9c511577d8de215929d8c37307ce0b4c398878928ae4ec4b3c574b87ce0b4c2b581532e961ebaaaad55514455dee3758cd2a48f117c923530d91ea23bc46a913526195de62d79778a877091ca1d57798c065b0a955d2ab11c15dde9da958109095d96343976489af5d3448184d711a95d3634f92acad03054c83754bda97a0eb2a2cc7110c165a0293dc4dd1f95422611c83c92e7e45dc1d24fcb8c165164a18449b8936) (ReplayFast.packedGroup 6 0x490424d927b8a8a14bc81d52418af24a8267ac6ab28f113f692082950eb249ec2a28d3d0e2213f492092d70e6e1e241699781052a235446988f510f24c2497f8cf4a4f71c4427e924125ae1cdc3c482d32f02214414a927b11ea4c243cb939319ea190c35596c30bf251e293dc7110e6e1e241698d4d11a94906388873705a613f414a85291a9a1e24bc088d511ea1e6c98483c719eb2dbc4cb89991522524c52544fd99ea490442884fd0d560a543ac927b0b5a16bc69e8b9b17461514343861d28ed49ee14a8cf516ee1c4439b82d30f12234cbba4cf5a482214427e86ab052a1d6416987890d1233d481d85452e4e353437596c3228e17e42ce86c8a48313f414a852919eb1d641978b770d12213c1c8933f152113f6388924124f61e241698ba919ea5de45d18d4d10a21d34388873705a61e2446996c310f217e4b628415022e13f293dc73705a61e249328d4d11a62384b249380a48314a467ac2950e221cdc169878916e62ddc9328d4d16de234c47095a92c922a42428c1e5052a21442608b7890a351340f2829524f64e541698cf50d161c4439b878917625e0496b8b9d15422144395973f248223d2a26c1e5052a2de29cac52916f133d638887370eb20cbcb248b7907222a842948cf4a653011c02184fca5cf0f941d6524190e62294920527b83ca1e2416987370e222eac14a8b790a52130453c8b9d24f62ec49c98d4d25cd49ee0f2829516f2130439b875905a61e2419787270d1e5a8c427839115420dcc67845198a324aa28acc68f2d813f6e038803b007201bc1cb8322852b0a547ed839b065e5ca20fdc1fb28d13f6e7ed9159052a07945d8857528b602da7edcfdb22b20a5438881e517622a84a2d97a725ad3f6e7ed85b905de45640f282d317620f9484488509fb745647ed829503ca1cdc5d88b9d255223d4452945b093646142fe8ba50d520d063458340a46f589c3c79746a2f713847315159a2b23f6a555caab212545663448aab0f4d453ea17918495570f9455545198bfa14627f0c60b28c651544194fdb83ca2eac14a873705a63f6c5d8867d07ca59e48448aa114b6516c24d85752822516447a8b9d114a5f0c4a74fdb87ca443c555c3c3155520ce350849f0d71174634e86b88687210c1d543418a5e23d447c88a50f9646148ac8594852b0a5491b871106820d0c3ca849b0a5e15d496b8a9305a60f9484496dd14990d0614a83430f2a126c29792370e221aac3a7878d0e6e0b4c5c28cd30d120f8c4278a9306e61d8c47088df20c220cca1e8341149a07c415f9329047e5eac36743438ba20a5491b8b810cfa0d0c4ce89a10aea02dc2bd874f0e6e0b4c3c486b30f820f8cb3c90891526293411f83d9292644e45ae8b7d055e1a8472884e12c193946388927b14f1174614a92370e221cdc5c08b85272a126c297964915260dcc3b188e120c2592454983730e6e0f94a1e8a4d07be453cb66963116f9146692c918486870a5491b87110e6e0b4c5c0917b0686126c2978519170a5164a5e4519893614bc14a92370e6e14645be85d116fe180c72845d18a5e0a5491b874f0e6e1abc2e885f91ca34614452889b0b2a127c5ae45d18d1e17442f88223037259248a781e68a33126c29787110e6e1d64197860b1f96137cb248a9307220dcc7288fdb1fc20524ac84343a2f612fc14a923717021c4439b82d30af651345c29459272623dc47a917d106a22941a18b7f0d3a180c2f0875f082a149428c4343852a48dc39b82d328b22df43a7871110520f8c8448a4d06864b5c3af963d15250d0e25f899d13421cdc292851d02220d0c1b99493152551365c08759253649945bf86350c06410a8bdc295246e2e04388873705a61e249ca849b0a5e29e4a26865522f62e14a5ed39311f22d743e597a2a2f70a5491b878905a61cdc388852f14f22df43939555108652f48bd55558d1e1c9c297871110e6229467b54bd87861e92a26c7890e222e042978a7916fa23543eb88f510e2237c9c984eb230a2e1420385f924554e56ae88294a7271e5c3cd93090cfa0f1c4dc89b5172e2a6ca498a54a46f48dc2b795d1016d4e0639b876306e62a6ca318a96a5af1cdc1b983c727021d8a14ac1e5052a2e1c0f29187246f130c3888737246d21464e689d1173a2a84a498a5a8fe721443f98108a46f0f94a5e51878ae62ec267bd68d230933d61b98cf494f316b49c99462852b1c440f287370eb20b4c3c4832f052a1a2442792650f4e0f0c1ef8b871542296c1c88b9d09860dcc67b81cb25ad0a561f287110e6e0b4c14a8aab246e130cb6f88e114f12aae0f287590f120cbc1ef83dd15425e6c52d4a798e22079439b9093230e0dcc555429587860a5453c923783ca2e1a53cc3c321261c440f2873705a6461c1b983c5155657ac53c5187ac922a82555c76110932e743058baa852b424c38881e50e6e0b4c3c48295173a2e1c5508bab0b5a130cbcf47958af651320f2c1e5230d0f3e15f957886eb4a245b741e5879e079439483750f490f3e1e781e5120241841ba83e705a6424c3ca9555109224c634487a690932954a1e8a9a8f2b2944a1e8a96879f079434b83750f4d07961f3873705a60f3c38697b703ca0ddc5268469272a15d405b945b2e4a292a0f2c3cf0e1a0b4c39b83e715560ddc0f2870d12021f2448288b706ea0f9c169879516fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcbe8857b0dd60ddc357967d2f961cac38584c324c22cec4f68bb328e219e496a8a64a4c31c2c37592612512191c47a879686eb1fcc05b97d10af215ec1bb86af0e560dd4be887f3016e15e4be5872b224b15cc5be43758dd62df40ac932106ea22323f9c72b0fe644945be527b8cfa5042892d7cb224a5f442ba858b0e4a15f493d51258e561fcc5be86f125412b9e597829515cd1fce29797cb05de1c2ca3f912511de44d43f951258e565f2c39493a328220f0c33e8b972daa46923f9c57509863e2c89296930aaa226447a84630b2a21cc27584ed087603ac09887f3081951b637986eb2c993ba6b4a973e979758d496a4b4f8de24af2279c031006a13ca583c5970b2a04dc06894f0959302d434c94548c131aaca2443778c1223741bb97d094f71a2cb0646098c120ddc3958a7b26322c1a53dc6eb12db1acc3dd460986ee1cac304896d0e560fcc5ce496daf9e2c7a304c3f117390dde30480b72f961cac398896d06ee5ac41d0d28d16f90dde1f187312f961cac5ca91291206240443d8377251a2d14a2d8b3b098214a427c841b165d0dde3e483e30e625f2c3858a7b07420dda53dd7cb14875cfc39586ef135a2944bea8b7c92db182405b946d12da5f4c398872b26322d3c5a291291206516c59d84c10a525c9453d8ac892db1cacbe98bcb0e562df4be589010f925cfc14a872b0dde3ba44b697d514853ba637586f31dd25f2c48087c92e7e1cac3778a512fab0f64bdb4bcb8e6244a488186a717950e862b983a0afa71cc494697caa8db4c64395935787d22c7a304c60926ae51b4be8c72b173951b638597cb0aea14bca3687330e561bbc946916912021f24984946994a22e5cb878b7c8c1318249abc72b172926ae14a8b20934f142c2a246098d665f2c2ba872b0e521c2c377860911c21f247c5879716fa42dc8d246098e56269c4d597d107e61acc19787330a5e5f2c177870b0de61bac8c287630c0e18241b7836702224d5c09b83791076069c3ea53578aea45e49ab8b7d28d22dbabe8c72b15ae0a54b6c8b1eaf9f0a5456b546d8e6619f4301946caf9b11549004a7b8e161bac43d88a509f629ec3b157cb8e561ca45cd57c3920a240c45b88a52f852d461f58aca960f2c1c14a8b50af932e0c3058b7caf8b1c8c355874523050bc6178976eaf871cc4b8857b98326385a94ec5750e2e14bc398929caf6f58d485b551b889610aa8c1c6870c4e546c8e785cf0d92460c3bb40af8d1a02bab0ec0992c395ece07182c8af5f024c0b357ab891e3b52bd3c4b30911549622b9524af47386c0c78edeaf3f1a24ba3579b8e764522bc9c49f0cfa16544788796af1b1cc43d5577d8bf24d0abbcc1c305d95dd6166871f11a55dae3d88f8b12014aae388867d0ae64aac87b57658e8a1f02ba5c123023a1d24a0357478e421e82ba2c7710a0a1c22b8ec0df059129be26184ea94cf299ca2d8a6eae130a5459491392dde2ec2b62d19916d144e689c8a5b0d0a1c344e889cd052a2ca4b848b8725825b141e188f50f315c262b98b692272296c386930911ea5b145c396df91de44d48ef56c58f0627444e6829516521d6419792c12ce20f0c1c8965b154151de2c29040a27327444e6829516520f549608b8716d21d64197857322724b341c894771fc544e61ea824322720abc38696c517562124350910cad8b0f54b6a56c1a5e60f2c0e5978d11e95a8e0a9924cad2f13248ca568da71632a4954544d8d165132880d101293217c2b3cca5b03962a82b1ec3c71541496692c8caaa11b0fa484656318d065d12b13c5b12ed558363c89708abd710fcb4b50b78f1e42da85ac78f2169572639d979c8c37478430d45e58e721792ad8c2e52b914d0e3419342a4b71c3c92d42f38e260bcaa79c03329e54746341934303964742abcc68b0d9550be34586ad016a0afc11f827d091254ccabc50d38d0617f49a1942f24a11d9641688a505fa434c3b255a98af2568c3d0977d0dd619a4a2455a38af2196c330959ba892554e37c8564a287196c8a154bd87c644c2a3bc37315414c3634b959aa0af130c2b9930d0f3e190c32388d5111a415aa2cc74d2d895156259848509124f94233952f28f1513625986cea72711442a553818d161b24aa986cea67f15ec3a790bca5af12cc55e85a503565eba728c49d0909320e2598abd0b4a581c68044fd8d0a5d9214acc8309360a5427e8a91078e5c7227ec4fd09360a543888a9106e62ddc887926524160f0c1ef8b6f0dd6292ca1997b316e60f8c6694aab8c86507227ec49b052a1c440f2873705a61e245bc8aa109820dccaff88e10f92234c2d68643173a50745558bb0893713f4728849b0aea0a54b248c8316ed394696b84fd052a1cdc169832f1ca24cfa641c52909820a54388873705a61e241978c829ca30e6c728857925421be485ec7b9217a1ef2728c5730f122dac72886ab096651e42fc96c30b5a16bc5be944f16fd39462b98789133a26845b58b810a525de47288b7f16fa1abc3a69493149a5cfc9b2d28911e94cfeb2492d7052a0b4c3c48b772b462e142bc929b174616bcbbc96c3175217e467a52d7852a079499f92d69907045c641533f87360cbc5bc83f52d7e0f9497fc1171d81320e9b2887911a6351496c8c82a5af079427e8851970e15ccb248bb089fb13f426084c3052a2dac25f88510eb2) (ReplayFast.packedGroup 6 0x2c94b9f8a5689bb1ec43d78651271d07ee3fb86f12c9a1c94930833f09ba2e3c0fd8add06ea1a045ba84c10a4e1bcc37583f32bb62e84a08841b0e7e44bc47a41fb8e4a13745c792610aea1fdc429800f0d560dd42d6870b034e13f45ba81fb14ad1fde3fb823c90a7205c3fb8725169e2e0a40bc72516491fde19f872524c213741ba86810e1629945c744dd89ba1c9400792610dd6334c1f187f7102e214c8938b2490a7420452b48178e4a003c37586ab28922e0a3fbc725001e1bac35594491706194e2b9926089bb003c3958ac8898f477c2b99234898b12cc2d544998e86194a245c07900fa06ba1a3c4c1068d0e7e07481290fed0d1e29384ea801f1ca40078725175908ee31a9044834b149c5f4400f801e0dd45e5867b0e4a0694a088b8e834b06945e5869f11de41443d5873d0f621c9456e83e3034a45a4395872516762e82007c00f047608f63928b82801f06945e5869f06ea19ec385848b102e003c655905911de1cf439c90510f620f8c39286f30dd6516c5f08af4801f1bc4392881706ea0cfc83781530d3e19ec3c285ad2d62214c1f49133120a240c48088b7117641843e4800f073e230422d917316e9003e1ba92a9001e13741e4869f0cf61e142d6872505de1c2c37583ad11aa1cf439c8975093217e49c586b90d76085c46c84a32149003e41a869f06ea19ec3c285ad0e4a0bbc38586eb0b7a17042fc860f0bf600cc4ba84990e7a23ac16988d5036a08f446c8347098a131c0074853a8b62cfa40bc375067e4834385867b0d3e1cec82c8853083625d4375872b082a24141e18a01148a205caef4a458e4a295a4bac7251741214e392833f241a24043e483752552240c43d8905116e1c2c33d869f0e7641641e184c109fe13e427085bd0b8217ec0e3811710a62c2caad96cd16420f2453e485386ea19ec19f920d120a22dc38589010f924aa4481887b0e76130427c84e10b7a17e427f87250dd6045c24cc6b127b659f44ba97bd2ce22914b9f8aca891706945e5833f06ea19ec39287290e16122c24c8c1b28b62fa439d920d0982241448188b710f6214c27f84f9022e1384589967f0b79214e3928729241a240c43d84c10e76105453984e110a613ea539c415241a241445b870b06ea19ec37585bd102f17e494144998bf645a4482917d1c66516c5f4448b834a2f2c19f83750e4a1ca4a2d8be9241a24148be848b28e2306a245c1a517960cfc392872906ea516c5f4920d120a22ec45b84c108d21a7c33d87850b5a1c2c3758499080e205c20a92830bf21ae42df86bb093a122c23f88c10d32094c5424853822e412c5894817834a4834481887b0e761c94394872b0de613fc08881171626578cb254499834a483448288b706ea2f2c33d872b0e161bac2de85f92506251c80e445d8e764a3219fc72516c908ee93083750d020694392945f16c907d634f87b0834b1c940d28b64834f13042939124834b0dd493086810e4a1c2c0d381a52dda30020d2c1a50e4a069c5a78b52834f06941ba92610d022d14392870b0de2069c0fa9241169a4b8cb268b3e83eb1a04b768b48834f4984392870b0de2570c90a92bd170506961ba92610d021c2cb76946924c22d14392870b0de21bbc0d28adb18024904b7b8c11150215d427e41a5a8d249845a287250de206940d383e505a607d45738bf483eb1bc437792412dee422453941a7960a490457e41a58d420dd434085ad0e4a0bbc3858575093e4b8ca0888f711ea23bc47c88bb106a420c3e586bf1066166430785fb0c1a069c0d28add10c61e0c1f282d309fa0ad4412883910a6205c1bf81f5075a23040c5845d083e12620fac2d307ca195c11d849703ea063c19f569584720f24add564d8afa4a82a34d4692b870dd49308681168a1c9438596ed15ce2e3aa38c5fb1c652b9e3788ae6a8d30dd49308681168a1c94385946917964854a0888f7117620cc2fc85fb28e21bcc37583f32e662f86aed8be0a8e34f6c5fd5469a4c20dd43408725174e4b8e24f9411253b23c483a52618e4a1ca45d651258f120b4c08b874325c5219639f886497b7054c2ae4bcb8e4a2e9a5d9d73b28212d163928bae8ba317ec2e84b3babc651b2573d241170529ae261856f0d0251c2532c4c30ade51c21bac7250e560dd45cc4a438e7a4a324edc73d21e90e8647a88a511ee45f4399870b0de61bac2f1963f0ec10dde35690b486eb5f2c1ba8731074202dc1bb88958cfa5044477905122910ddebe58375074202dc1bb85750e164c243958731251a1bbca3443778e160dd439897cb074202dc29788f5114a1d8c8c282210aea21cc27988f90f9623bc82883770e56176494e87ab0b2a04dc35380d10886186444a89db00c1280695f95c51c9e12bc25a803d128e104c00f9635010217dc11485ee8fe71a645e543a186ea1cc4be583770e561bcc37586b12cfa1fcc4f683d32b864b041d049ed87da556c189946c8fe70ddc1ba87310e561c2c37987f311ea23bc45290510f561ebc35383e32bae2b9a3f9c3750e625f2c94683770d621cac37589ed168a516c59d87f3165d27b6be583750e624a3452147f3a41a4a244814375afa20ddc94d87f3016e5f44be5872b0af244941ba97d10fe602dc2bc857b0dd60ddc357967d2f961cac38589ed17b62d14500928911ea4c243cb8a6b0cf24b524f6c3750fe6)) (q (ReplayFast.packedGroup 6 0x17be2f78375150a04545c3857312ea23bc89a96c4958f477c5ea45ef801e0dd42fe81150bde2e92424cb11052a2d5a2f7c115001e1bac2fc8ac70bde1aa43958848958f003c1ba860b022a1bc456385f9257a2d5c14a93db16212b1e395894708d21a2c23f8a85093a12cc1ba8681001e02dc142857524265042542c11515071ca45d84a81adda2f7a53ec5750a5e194c47a887309e623e43e588a511ee22dc34091850b7a4e2c3b486e10e6e102c10c84ed160e000c3f847b38bfa1eca517c3eb15a525d62b992a8913f17f444f4379917e0de2131c2650196098a45fc613116308649c54725a06a168c7ae45eda26a4a3a142c52f016d045608a82850e4a240489091990bda1ca45b347258e4a25d2142c5ed0e520a145c247258bda1ca48b48ba3268227b456f4285916225d20fdc5290982342a08ac1152e1a25d208ac375001e22fc2f6811503f602dc3c285ad0e521c9453e8b5515b628bc518934107a6241448087f322422a0c3418bd30d4e117cb0a8285118129f639284c3001e17b4398872912ea2a04576975108be24048908a7c950325d434586ef1502116cb064a8192ea4d044809121098629f62ae8a7382a64c724bac5ed022a1ca45934725801e17b408a81fb016e1ca43928b4b159a516cb928b40917f5f0cbb747258e4a17b600783750e16205c2f648b18de222fa40bc6810e6217f48b489051206240445b88a50f925ab495445ed801e1cc42f6928d022a1bc440b8b21117e2dfa40bc375001e1cc43d789010f9232ac1e1870b0d024c4448288b712062294b5685f92f864a3408a81fb016e25d437986eb16362e043548cc12af20a2c91f45ed8bda003c398881712061eac35383eb159d205e2f6800f0e624a340fd80b706ea1bac45889010f924aa4be1881714e60faca2d8ad294e70fac56d86a925122b42458c5ed001e1cc43d586a726822b3a40bc3eb15b117b608a86f10bda22c4539800f06ea1a04398870b0bfa45a440b890512060f8c45b88a52d5a4c42539c8bf164122c62f6800f0e624a341ba86810e1622c498887af120a240c45b88a52d5a17f45bf48b18bda003c398928d07c62dfc40bd1691162240a2f6c00f0e624a341ba8681022a07ec05b870b102e0f8c98887af2f86240c2f68975801e1bc437588bf16461aa4a2d9289163122fe0b297212499205e0078731022a0dd437988bf11ea240c65587ab07861a9c91f8b168bdb27b458d4115801e1cc41ba811512ea045400781e5073607ec05b87a906ea1ca437583e90bda229453983f5211a2bfc53e8af70a5243dc40b85fd15b65e245864a7d8aee403a539c729001e04543988a73170a5eb491e4a73801e1cc439481fb016e17b443d8a732096105493397a894e71ca400781fb016e04542f688a507d21cc41ba87af1202418453985fd21ee2ddc907945b170929ce3948ba291632294458800f06ea1bcc375974f2c7e494245fc8a5001e1cc438586f32bad17b61f4890326b914ce09b81a922ae0de208ac00f03ca07ec05b873106ea0bbc38585ed0a661a0494683c9149a0fa498887af120a240cbe188b710e621ec4528a550d1612cc234945b08fe292c203852925fa1304aff85c109de045410c87f08a670fa438582ef0e520dd400785ed0a6607940fd80b70e621e142d68a5915be1a0c11c8a7314fa2284b2f84070d1612cc23f845b16ce515c35388be94fb4144a2b4a738bf217f49ed8ba28bdb003c1ba872905de1c2c5398a7d0a67079439889c3138e2ea41f48817284656dc55d85330a6a17b253ec3c32da929ce1e1800f0e6229cc1f487af120a22dc00783750d0207ec05b870b283529ce1e183e9001e1cc494683750d0207ec05b870b0dde4c443d797c3170226e4bdb4a458d3211fa4baccab11de41441f487ae8bdb087406985ec850b08dcb5141fb83f62d3c3d4858b050a51da40bc7312ede4deca31428583f61ca42b7857505091c9639482858de24af45c241fb801e0dd439481fb2682079448087c90ca62c9a0fcd4ab03f107ee0fd89010f92448448188a5001e1cc41ba87290a5e194c8c294630bf217f43928817050a15bc99d48178d621ab45cf4285801e0dd44528731230a17f42fc870b0a5e1d8ca3187290dd60a14b3e92890bde4f6c56d897715ee2bfc21297492c364152142c36f0e521bcc37786eb173e2c345fe90b5050a55e2392cb2127b62b320fdc00f0e621ca48b487ab0f5e5d4432083e9164e07ec47a941083f72c8445291850bf24f6c563400fa4c20dd40fd800f195623bc89a86810e4a1c2cad58a4512ea205a522d6b104920f4c926955b02a65a4c57e4975a4c20dd40fd800f19562366477823da10641441f484dc801f23643928b25047a49841ba8681282223dc45b83c3001e1c941e495cf14ad23661e1823d24c20dd434081fb282223bc82887252ab64d0456e4853a1f61ec2329c681282107ee39281fb175d08f60fd8725175e1c943298853047a2e3a19fc3c921e908f619f837524c21a04392870b047a572452b8b7528b62e0cbce84c70e7a1ce41e48add174227b4592423da4c225d411e857311b125d6007868b0e4a1bbc23483e92c1a2c9246cc37524e64982429d6dd001d1fde11c83e90751194e3928b8f24c20dd448087c92552003c392870b0ca624043e48cab0786241445b8681170627044de96712836) (q (ReplayFast.packedGroup 6 0x732075c70b06ea19ec007860b12ea23dc45b85bf117615cc3c185ad05de03ac350845f221a1ae44608253042e128c85281b481d70414375800f01d602dc35987b90af62d6a075c37512ea23dc45d88f5001e182c33d82ef0e1620cc075453591ba041228cc40b0c2216f2254d6e516b51186355914c81d715bc29784c310e613ac20584ed12ea51fc7c588ef0262226489a92172642034407581090fde217c254860b14f90e86345847e86f3442c419433182b24c943738556863b13240ac855c86271a6487e42d58792235c8bb8caa84774a6c11d41fb8e6a106c352889e836f1cd48a2419f8792296a08ac68d265d041608a8a8306ea04144ba8115170e2d3c08a8b2906ea041465583c9001e1a04a0880b728b607ec0cf83c3022a1cac3758b7916d2296caf38a011749067e08a8baa820b0dd434081fb0bde045400782ef0e1623dc47a88ef11f222dc45291350f964e2c2de90f70066102c0db8737020a28cc1988c15050a15d43b488bf160d041600781b70e6e1b8c370819f06ea17bc38588f5114a43dc477913505aa1a8418e8379020a0f0c18986a10ca20dd434081150e162f4457789ed28da2cdc1f1942886f31a8408a837928b62eda1bcc6a1022a0e8457742d586ea1a042f788f7116e003c47a88a521ee4e2c45d88ef0f0604542d686bb0d720abc24e82d5106602dc1bc857308c2448c129965d14cd118616a83750d0223dc45d85ef0d72127438588b70b7a101c1bc8489001e23d445284e10ed2139c2b98833016e1aec069938b042e06dc39b90f7022a0bbc378845b08fe1a64533978f0a662b34462906e86f3003c47b88bb0bde0dd434082d5106602dc35d86b901a622dc9c58217036e1b8438585bd081600cc47a88a521ee23bc89a88730f0604542d682ef06f211843e88813036a448c22f8acb28b604545bc41b5842e094c0da81cc88c327eca2d919914150b5600781b70e6e1b842f788f5114a43dc43988f7117622dc08a837505de1c2c18e837913ce1a0435d86b901a64e2c10b85bd081600cc3c0886b094e14bc16a876886f314d4b438768863b045400785730aea02dc5db811528b62efa16ac6810d761ae4069938b042e0de42de41b786ea1a042f7870b11ee22dc2de840908164e2c019800f11ea229445d88ef0f0604542d682ef2d5a1d7c3b091850a6a136445f9781036e146418e910d0d72034c16a85e10ebe14d414290f70f06178c230945b13f50b5634086b9117e000c16a8379aa7a20ec1bc45e38ebe14d489a878308c2477c50544618d72034c019958b0fa21f0c4098461039a094c89145e1894e279c37a431d822a003c89c831c8a33003c47a88a50e1617bc3af828521ee23bc89a81fb06610c760fd88f7116e0dd434085ef0e1616f40cf800f11ea22943b0875f0a6a1e0cb5684d92f020c741b784e5050a43dc4779135022a0cc43508aef022a1bcc28c8be32c960824a888e428a33516c1d0c6a10c9e04545df8b3b13da156c0ac8b36866304541d0431d86ea17bc9c581b7001e22fc177833103ee205441b8378833f07ec08a819f0d3a1a945ea419f8e161e0c1ba800f11ea22942f788f7116e1a0439996ad0b7a1d7c26c97810a6a0c7405b9251081643dc4779135117645f40fd81150bc60cc40cf86b907432f9ca2d8ac71805067e00787330bde23dc8be85e1082a178c47a88a50e161d7c2928375116e494445f938b11de1ffc08a82ef0de21baca7980c701a603448868be71622147c1d0811107c6067a18ec7330aea14620fdca85001e0c745328407063e0a1405b837503f619d434586810aea504447c87cb08fe12742ca4a658bde003c1ba870b14ca02dc542868127225042532c31d022a1ca42598bb128b615442f78115001e0dd438586f10d0216f442c88b711ea239c65590f7257a4afc5a183c914cd0c7608a8b8703f619d434585ef022a0dd4394870b14ca12cc18e4a818d024e444ba4a6597621a04532431d950a1a0418e89748d371a04b76431d91ee22dcb0185bc83f704541ba86f3063a07ec542869b177e25d447791352d26054c0ac83bf166d1a6e1ba8a850d021c2c08a81fb2dda2e1a0fdc31d0dde17bc08a800f06ea1ca438590b50d361aa40fd8bb1020b0a1405b8681282215d447b88f5116e21cc452938b230a1da40e386e106de041427641fb8bde045400783750e521c2ca2d831f080e07ec34085bd116e239c87b8be30e664e543af41fb97b230740fd8bec863f1a2c2598b04863b1ca408a8bb10e160dd408a85ef0d161a041e18cab11ee22dc2de840715ce12cc5828acd0b161ad48f0847f06ea1a042f7870b078632ac47b88b70b7a101c24493b511ea229418f800f15021cdc18e4a818d0216f4205938b00661d7c3b0853509ca22fc7338da70082031c8d9431d8cd2003c2f78375078632ac47a88a521ee23bc89a8681063e0c7408a86f30dd61b843998b3b2cfa2a0422d8aef176e2efcad8855b223a054cb544a818dd619a4b3e870b0de646645408b012b6244740b996a896772f448cc8bfe960b11a423f4ae786ea1a042f7870b078632ac47b88b70b7a102c9c5803311f21f2c47a88a50dde045400782ef016e0a142ba91850ed21ccc39b88bf15ce42d43548a2b160d2b9e38583750d0204545324acd8ae62e1a565c115170d2b2633a847e94cb2e4c5c38a6516d1) (ReplayFast.packedGroup 6 0x4ea4a5d91ac99f7305c2d885b719f608ac15f81e899f733ec0e394e12246305c2d885b7235a0ba411794d30cda1c0c2d88b9d17624e2c42c88f5255215ac4284cfba2460c6c67d51ad8cca19743654cfb8e0a16c43778b9d19f62ec28abc5a3285944be37b86ef0ef1448e37b86ef0bf2448c3bb912ea29b19bc32e827b154244e452d4cd9995a16ec66c5145aace0f0289cc3cb236d448e2fc865d182e19943659123225f16c45ce85b3174a17f45d7512393a2273460b85f921e94436ab383bea1eb199432e86c92342039c79f50d18dee1c141b3828b2765327664e8c96a14b0afc13e4ab98b6216cc55c48998cda197444c4f7b88b24c1a685c5b70b6a3dea55ccab50bf62ae2299c0cf0a6532d632e86ef0f41305e65a8bab182e0e14685509782722212840cba508362da260bcbab1e8a355c65a8c170b6219b42d9925308ae4a6260bcaa1295216c45ce8c1714b53e367c68aa0a0e3197437781790f4541b6a098d4a9f1b072c65e4ce38396296a65ac32f0dee1c142d885b30dde3e3431a901d0ef22fe41b48cb51726197437787a11762353c2b88d53170e53f48b24cb58b6616c431a865d2e8e16d42d8952f19c632d468fc66d0cba11fa65ac5b10b6618d437b86ef0ef2116431c822f0b6a54bc65a820d0eb219b438185a30b3a15945ce89cf17622e1c2b98cf31946347c0678137237d41562d885b3206301e403b8638a04f16cc5d2501d8b6616c47c6866d0cba466c22b845308fd3e365d586f70dde1ddc6854f7ba0aa45927a5c45129693d162d885b3173a17ec5d24e678d6e338a6d3c5bb1739342e2d885b3173a2e942fd962699eb1bdc3828291051a0d92660c5b10b6e09ac60ec22b03d1305e0e58cbe982b199433687050cba55a2608c2cf0e3a08e40e5906b105e0bf2600ccbb0b76347a5ffc66d0cba113c2424bfd81f2538a5fcc6f70b6216cc377863504521de422c863897eb0bdc17c8f7a97db54045f5c45509792f9e22b883697c70b0cbe34be18cc619ac3654bdf801e5c7c98b4bd58af61ef25e9c4550972153a5e8c45523592f2e7c68fbb04b6366a5dfc67d20d917968b491170bc92ede05b8b8e96ab155c87893a296a73d6481d859320652d3e7da8f8504b636525a6c771219d2d162c88b438b1e40ba5a0c7310ade1c4414285ed28f92cfe14287629677594c8384b118e8a5122587c6310c660202583c6eb0de22a12580d0311c2a123c8134af7a06a40ac2478e1a95e71d3c2658a8495df1a9cbc64ae78d5e1d34b3e4acd831e3d142478f4a9597123c6dd4ac78c425a22542c04b009e148a541c6fb21a129f627b8ede83ef0cec0fb4a6b81e24be2430c04f2a751fa60a0935880c3594484b400980c21e0443087e900121072533c18b1c050eb626497a1267a0eb4480865122052396894911711c910ae224842a94cb1cec8814a0b8db61e62500c00f0f1e19b4237969e93f70f0c1e2956293db1be42b087b893571a14b4a48d7a87a418cae448bf89864a5a44fc5ad2e7122660558486907f20fc1d546598cb25e7242ec5c110b223d465548378b6616c431d4825a2ae06a2409c8b726851eb63d688130db64eb2409d1030daa1eb23ffc3e7290d1cae33e879887ff17dc2f883ff29390ba611781e8849b0ba412683c08e53119c53d46f5801e0cac193822d259d184675d818f1bfd17be6fa818f1d59094e12988c08bc7024401645198f1e595a279d3af2f32565c3cc44a3850a305c2938bea8937003c01d803906510dd6b848ae0820b003c038803b007201bcaf440eb93562b62007c2ef0e160dd400780eb0e6a130429481050f0e128c340857312ea5e0447b88f511de22dc439887b114a44d428c84eb09da1d8c3af840901da04cc2fe91df098213e442e841c83f715bc81d410583f6126c00780eb020a0dd439486f10dd613cc5b386af248202dc9b2865289e7003c08286f1248202dc07583750e160bbc19980eb001e1ca41ba85290e1613ca24dcb5d03f7003c075852909821cd408283750e161bc417784a3066602dc0fd849b10f6229427c875f28c610542fc9459248233d45fc449b86ea003c07584a305de1c2c19980b7020a1bc492083750e16003c075852903f62dfc1ba84a30d021c2c47a81050f320f0c37996cb001e04148c48b1b09360fcc56944a3894603ac00784f50e160dd429481050e521bcc37584f307e6576a279cba303f62d9a199c4c10e6a14a43c186810ca615d4bc088f711ea23e445b887310f622943e5851909e64ca427d90f72bfe184c1998b068bc30a5458b45bd8c1617f45cf45359bee3ac40c78f2e895316f456d434189522c62075c10501d61aac29a800f06ea17843ca96e5016e178c39b84a30ca615d41a045e386ea128c32988ef226a2b4cb648ace8bc314d456886eb001e04148938295163103ae0758535020a003c37585e115e6449c14a8b3c8bc3003c2f080b70bc60a5456d45e3820a003c1ba87290e161bac893972906f22cc45358b468bc3574408245bd852a2c8a254c29515a106d60da8af686f32c3c14a8b5481d714d4082800f0e521bac07583788947041400787290dd60de689381cd964e0a5456f41b5852a2d02075c0eb06ea003c305867b036a073405b83790ca5073608286eb0d665744a248b6a836b03ac08286b309522d72002c217056a20944078781000a)))) (q (q (ReplayFast.packedGroup 6 0x16c42da952f1a3d0dc6031901c86c316cc2db8225041502a6140837106c202a41fa43718bfe02a61b880a907a62a822ffc5f900c60dc405482810dee16c43778aa1101a273c5ce89fd15721dec2ff8a16957317e403182810dee16c43778b9d13fa33647a5877a942f3d2c0bb8c9c939f018c14087050dde203419445ff819e087c2fc806305021bdc2d885b30dde2e945ce89fd1396273c7a2880d0bfe1dec91c8f4b026e285a4a8cc6d032a30fa1b8ccb51762254417787190f060b3405483c30b6216cc5d28b9d16521a0465583d511ee23d41b888b7105a4bc42e0895389be0c021b0c6650cde0a941b08d1892a30e6c177866f196a02a403182810cba0f84406827d02f60fd462f480d8cca19bc2d9909d1019214611c942886c316cc2db8229041502a681380a906c233f21b8caa119c62e721b0c06305021c14377837118e60d84535832686c30d84550437186c2018c67482810e0a16c42d985b70dde010c19d812d198a082c14e828b213a08341148c4319ae0c9468480c512a22ad455c85ff24710d860318ce910a20a042d985b706e2254c662820b053a0a2c84e807b1886335c6588c5b06c231cc0ca8c8b294630b412d80851045254e0318ce905de0a042d885b7067631cc4a9811d00f604f40f58c5692a70bbc0318ce90b6216cc2db85b501e2315ca5d81eb1a1201fc2ee842919fd2146025804d10a102a603185b1015232fc00d80671dde254c0878c5a997f02a465f92b9139a2a8452d83c5182a2ca265fccf5176102a681380630cde1c142d8865d0b6e1bbc1928327038e2e7465f85f905d24ae45d8868101524e2c13f811510b20abc5d588cb0d3a1aea65fc28113fa018c37786f70cba1dec7a587a300c61c1437783270cda19745d880a9090d2146639833b1989018e428828100c61bdc3778f4b296a1dd464cc07d00fe0e5a649c07d00fe0e3a457c8af18cd305e60b8c9e888b324c22284431a65324e9c68d42986b113ca5a4c17993217746524a199926355a031c06314320c3ca544a2d8b6616dca4d4063982e214414086f70cca197437780630d961dd47df814719f5018e0a78c35182e214414086f70cca19742d985b70b6a1bbc36486cb0f4649ac11880e71f7e082ca82950300c600b44308a2d192733442ee8d2e986b21446ab4c1790a2355c7a28baa97cf355c69085bb197d286642885b11aae34846d38cbe93fb0dd45d74851850216c42d9823510a21dcc5f389fd14325284929905522b6115c1c78c17062a429438286ef214e16aa60bcc17046a0a044fe94a1071e16c42d9925308ae286482a915b0b6e1c1485681e9214a563cb2e4c1793fa286482a82352942456c4288281071e0c443b98cfa982b19bc382910c93fb21443b98c150dee1c0c2d9804b009e28b428f89e922da27f260acc1710a218c411a86f70dde30544e68d16982b305c4288c1517ce1dcc2d54c1797ce1994a264be797ce2e4a60ac5b10b6630525f3c8510ee616cc14085b7046a082c332866f0b622f9c15282ad01b2427ca598c1588ae53425f3c66f0cca16cc14085b7046a082c5f38c150d8e0a9c06d88510c621dcc60b94c30b0e354a60bc1412a0a552a60acbe710a21dcca5993a121f92f9e42887730b660a0437b85b124a64154935909f296521462d98281046a16c49be863a8c374d0c9cc943c871319b432e8484850332d4336865d0c360a0411a8851139a2744140861b182e199432e8389161e0b0c8d4485197ce43d423f42819762214430d91230b622e7452d828129523e32140c5b3174a16c45ce88510502186c1b787050b6e1bbc1c28381175e07a4195925107864962428c6650cda1c1432e89d1139a55a4140861b06de448c38285b10b661bbc5ce8ba510a20e145d7925111ce238445b87c9271632ac0e383c30655214659489d10c36448c60b866f0cba52a4b1e8d09182a324c0b98850982b448c594963d1a12186ca5489d1182e19bc32e8c15194a05e44284c15a246186c0c681891a320d3c64042818c36448c2d88281062252a465e8b9d1542072c52d8c350c360a048918311295232f42d88b9d1542072c52d89d10072305261ac61b05020c44a548c170cde19744e8817b10a309f461a88508503448c33787051a124534140816f077e46ce5d891adac7a2ca2140d1230c3652a465e8d090cde1974140514da246342430d866f0cba0c545d88cbd01520a0661b828104c2296a054c9d1007219bc38285b70b6a528c1df8b290792296c08580a9005943d62d885b3046a43d287ec6650cba1b3a87ac4530c754296336865d090533eea5c8c6890a3186c8918c170cde1974a5494c9214a0f844288bb0986b197403190f490a331ac684461b99f6186c8a694e10e0a1bbc4e690fd06520f640bd8a5b1a16214461a50fd99f6186c337865d21fa2a845d885b1173a448c52d934310b223d4832514d8e0a16c43778325173a45345d8461b99f6538433787050b62197437790d10c360c945ce8bb1139a2a8462d80f1222633d465881cb14b602a41404cf595422734332866d0e0a1974b1e83cb165255a452d4ceb88b220da30dcc17057e33eca7087050dde186c1f0849b065205c4085817b19ea47ea30dd4e1182e19b49b0861b2acd32ce6358bb0986b337465d825b186932b610c821d1959317e6598ceb05f2317a67dcc1719f6) (q (ReplayFast.packedGroup 6 0x17fa13bc5e5053e09dc6b68251008236f40228ea5051a3aa40008057104517960228ea50bd2427475180411b7a0a7475f828d1d52179412d82591ada3ae45e081790bff3a1c0c68e9a8bcb17fc2f480411b7a0114752829d053e196c85189251252179449987c12eca1d3c49690b30c063b722f2c045008e17922ffc68b053d17a614f868b2146011475285e91dba01046de828d1d520a7c331865b0002015c63f8c7d136e1adc76993d50d321a446b690c90bfe3a8a14fc0411b7a011475290a318fe31f45e2807901b2036c7698299053a0a7c75f867729ee47d476e86cd27b620a45e18adb07d628ca5e1cbc30d6e3aa25e2c0411b7a01147528c7f18fa480c05e4bc3808a3a94020828d1b792f0612c81731d712ef635b8443247114ce10e8532972b0be472e4361811e02ec50e836118da05d463d84e718a10d8650e8361011e05d46534361943a023c05d836102d622be62a84e719450d8650e808f0e061c140818bbd17821c0c3828103172a287401b80bf0cda41c42b58bc5018e03145e185a308aa2f343638361115e065464848af8176101c2d98bf11132444c02788af09ce02ea5e6c19519112f1605d8bbd1876139c6244b9581762e5463184e71a7d2f0e0ca8c8c972b02ec5ca84e118c92f060548c86977b00dc2db85b518ad2e5627280ba873b1bdc381839d0a3d287605d8407089319b432e8486873b1124a61438988aa151a047c0c90186023c6198c210712308cac0818918490e26064808f071230cc3638c37018630841468c290dbe30c42ee8a1d00922ff41ce4a1d817616c42d9803b177a28721cec08f01920e240618c21051a30a461986c7186e1b7c61885dd0cde1c142d98c25172a30b41df8b21073a0a446174bbd8b76309a5cac08f01920e240618c21051a30a461986c7186e1b7c61885dd017616c42d98cc1184e16ec5ca408f8186023c6264361809a0d848d390d0942f1cf416983ac811f023c8b383888d8f115c363438987124ed450b4ab1886a1f52540c4390fa902ee6908f4b017528f6aa487ce942b31141a994c494231ad41644a0d896e4152453c6650cde16cc2db8227041642fc1a680e7236118060258c42888b1c7445340bb9a4216c42da952f1a4230d405d4389819e032461540bb8176068c2d580bb07122ef46908bff179e1114a5f8c530c02312c6a18cbd19be010409c8033042e46f2300c6650cba314c3668d2117fe2f3c1c48a3d01762ef422294bf007a16c42d98c09141a284468594b5088e2f045e18c0f181628543008bc5179a32dc558884f15012f36247841b212e311a5e2cd251a66106c84b4bc3977a2f0c6998cb9027200cc5e64bc38d6e31042478cda978316c42d98bc1178617ec5e24c538cba34845ff8a3d0cca52d403c86c90591311602380451991304e6358b90950302eca5f85b118162fcc5408c1295472a8c6944a818e2a02eca5f869b0ae62a0469a8d3f1a5232ec66e906d027200cc10d90cc97ff01fca5a4bcf8cda16c42db929903d12f3610d91bc977b034462243899a420e24a5a4b2f811e024c0c24a3d8cda4a6205dc0bb14792ace11a90ca947b28f46904a61828a06ba51ed4b5189a0e269da8bfe81773484332866d0e0a16c432e85b30b6e16d437780bb21c20e24a5a952f1e9601fc2278a3d14c25884a3c91f318a64a640bc81e90656532c67c8c5b15652986690848b2969297e33d9644947b34dc2478d2c945b0374b6743898b66438464f848f145902ee69085b301760e248708c9e8713348461a8d210b6643846908a5f0cda16c433787050b6e1bbc629929907123184174816b02f241c465b90a719fe0efc51e4a5f98a62ef433687030cde1c142d885b319a234b4630838902d602d40bc90710ad633fc1df8a5f18ee2f3c59083c914c1297e5e68a5f07922cba63bc0310886031c02085fb0c024ac4094813518ee349c695859f19ad2ef62d990e11a4902ee69080bb1779314e0ba8388977b30d469c4bb9827e06ba553c6f70b6216cc37784b30b4618d492987788d8f16c42d986c694bb10dcabd4a2d986a3282363c6c723350d4e1a98a2c817702ec65180bb14b92a8e69f84f718f52a2e1e4879e94bb12741c4866d0cde1c142d885b70dde05ac838817902ea0efc6838c6525324e9c2d885b703da28f465d40bb893a348405d8ca7071205ac0ba8c5314ba52d251ec2fb15162a9c1e48a3c94bb11442718c8e817702ec2ba87030cda054c2b5849d0b6219742db86ef19b22ee45de92b92c921e8c52e8aa303da072c64b8179071133662b780ba99af142c2c040bb886a031c04684a710ce1f9c05d4cd18b664382662cd571cce34e24b1c33b12c532fe09f93588bc7012c07c85e299631bdc3818c5f8096013c28f4c5780924c2a604c5b10b663022621c0f1222530fe07894f4885716cc2da842a8bc716dc2da80370bc5107e470875e801b4ffc2ee800d083d30f62ce854697f302fc05e46df8b6616d436f40a1829a452a003c00701412ae6130937883e7084c19d81f2942f030c0678c40939f26a49a1891a92a31bdc3778bf90eed02a64a88189031630f2031c06307c6273c054866f0e0a27341f291451651273e332866f101b012402682ac8bff096c41143718d76442c395428187ae2ca2054c28115c1018e1408ae1050227f405483710dee1bbc03187770d8e) (ReplayFast.packedGroup 6 0x1f1a4b7c149021e003c9fa84510a9654b43b6958d07fa0c624b5c14908a2153c2a387710eda1dcca9c831927ea1334ac64965829a167c2a785470eda54e4280831892bf00bc3c0895b8fbe550a4aac74b0ef5254e00886f90eea4fa411a92a2814b098405249498876110c80a49458cf61cd42958fe092770044380918f227d02b634c8245015a09f2196c34f065a4e1c007974a926f00cc9b548fb908e45fc44888fb0ab6191c3ce41bb84f209fc0dd81ea926b004484c9298925b004404091a704661dda491c01101ce31648d3877692371ac479894992a810d9e49b836690d300440258d3090a31c5c2b992350ab1205e012846b2d4a33bc24346e58ea20fbc50145ff9f5a36141308f688ba71d1439087bb0cb61e8226dc71d264513660e58f8680af015c7e382fb1ca5126ea8787090606479223ec6890d561b2a19fc45f21f25b2217fc7210f490416007907680db1c843d1405785ea2e52028c6a9158d00ee1e487ac80730b342f240378d3e0fac956401591b24e8a008c05100720054036847d239a08fc8dc801112b626d44c089c50ffe43ec02b803700761cac1e1949080db00e400a91b90022246c4ad805700a22714036873d067d015e38d87171352015c4e2403d8d3e1aea00ac039007600f449d8015020a26a439186910bad041608289c500a31a5402841059236072c2dc85ad00220f2c65588f711ea23bc45b882d20a2273c82e85f9020a256c9ed8868820b1c7c3c2873d059a254c3eb4051ae8e00e200ac039002200dc00a803b047e47344da810513521a649d5827d07860abc028867b0d3e00dc01e8cab11ee22ecafb86be820b00ec01e885080a301444e24071a5e632a482e406f8e964f6c82582090ee64f141b4406da3ba2602029c7470c421dd201cc06d002200e44de870d00de014c40b88ef20a22bbc03885f927b6277a038c011007226f4037873100a623bc82887af07c623d445288f7116e01b438688170b5a174c12887930f0a597c3b0875f06de136427088d50596575c24d892280df00e42e98011137a01bc03889552e7e23bc8288aef12bd01c6037806d0ba6004401c89bd0e620924082893520ca23dc45b9631268625bc30585b30d6225cc85a928d12c901be00889bd03ca252401c89bd00221cc403685ad0f0a174c49d906507960dcc16696f080db1b9449d806d11ea22942ff8011007226f4386873100de25143b1406f8072174c1e585ff00e201bc372839500da23d400889bd0e1a1cc43c2803d12b620b41b982cd09b60bfc2728cec8dcb17fc4de803b007a0414372869127e11b964b58295130d01b601c85d30d0a26f43868799078601b401c85d320ca24ea2ffc01100a623bc828916900a623bc82885ff0dca5a9c4d846e5937a004402988ef20a22bbc4ec40538072174c34289bd0e1a1e641e1955b00a624b22ffc011137a5dbc4da45d3923647344da823f002200e44de870d006e00ec01e869f0cfa1a6413e94d7055e0f0c39588f711761aec2fc860b0ba626a2039c69f0cfa416201cc9c50072014448d4039938a25dc4ce8695002217fc4de873100e61c7434185ad006e00f401c8239059e121c22d87851322130c353944a807317fc4de80730dca01c403782ef0732072c4c080392ab647844ad928513691b96372898092ef1a5401b803d20bd01ceb24893a807301bc01c803b00e6153c1428e3f1ef20bdc7b64949820a26024a2c37312b524de14583689267139c80f492da0ca1e641e4893692530dcc16682fc924b010c916410585ba0412491ca2712462524490c1cb2d1921a68b489b08dcb0f5c4e245e58b5a42c2198d1710cae0cc2090c1951d3501b60298fda802f3c4417d8f2680273b9c6ed8e90802317944e680110f9a2602008c39b00de1acc0088b1100e62374b72854702410046037806d002600443e68167002e162c37244e9a7f6155a00bc7cd11ba005c38b89a32ba226744ad89810932265a00bc01300221f340b3806f00da1b9400980110f9a059c03788dd023a1d143c68039002e00f4ae884d510d225dc4c589f7140e056424c81171cfe13a470f4869802600543908cb52c92474a3e0c67d25c504860378013024226044ad89970f82268a428c723258d20a634c827c8eff1dfc7ab45e58bca27323e0c117007200f42938c791c4e3b1427481a68bcb17944de898111ba0a544ad46cd8ade41a234bc41b21e517fe02b89a88bd31ccc30191848bcb17a41eb89c50bd227349b483d507860fc498c85e502ca054c038806f072e17fc2b9933711de44d499045ff8f0625944a28a051242596c47a93848bd323fc4e645e58d664d3223ec3d123b50a7e342885084ef4d0c1e2972e80b31d5c00782db0a31015e393915880a30f7c028405587d20b3c1e3979880a7003c16d971e80a308fc34b94d6800b013402486750cd20ab2001d543091e21a2000c00100a635b2000c00104a20144002832f008236f40228ea5051a3aa4001805704b63a8ca4c82ef061e0c6c75787f11c51014e028829f02f611f476c8e2909ce3b1a028ceb9008a3a940208dbd051a3aa4000829f008a3a9412882591d461a448644001808236f40228ea5051a3aa4000805710464ed46b64005808236f40228ea5053a3afc1468ea900a2014c02a80590bd2427475185e504a209dc75c8279000a0bec714816f02ea))) (q (ReplayFast.packedGroup 6 0x31dc4bf8469078e0f2449c89191c9e02d449a81df1af533fe4e19255137533f6719911724191a8e351944299f7045c895909099f34364afd4cef8ae633ba67ac03300620f1cb9145c1806600d438e85c099df130c278482f860220bc1324ced8e2a1702196c141065933a6a6c82fb1022229e3f78988802300444534601802218025e8c01117a1338e0089566982b004460a4cdf8022342a5e9c01117a52c3e0088b0e9403004450048618022218259dc0111675336e00897c48fe700443f94c838022320a66cc0112dd5335e008978699a300449614cc980224572663c0112ca5330600895ca849f00441274cbd80225d2265cc0112cc132de008967499530044b504ca180224b5264fc0112bf1325e0089066991f004484c45678022159a25cc01109713236008959e99130044a494c87802255b263fc011234d31f6008919098ef00449604c5980223162636c01128e5318e008942498c300448274c57802247fa62ac0112231314e00891ea98a3004479f4c4d8022331a623c0111a01236e00888da988b00448c74c4380224132620c011215130ee008911c986f00448894c35802242fa016c011005902060088080820b05a408280e301ca30c6356868b0d9d0416007816d18620414acc87450eee1dd42cf909e820b00440b6922f0d5a30c400783f5020a2ff4116816b213e045461a87750b46331c364801d0d0e07a261ac3f502ca1d243b684b30b121692618c011001e30c4587838d029a0c9c619c6fb0ef130c691786ad0c4e007400c801b00ce06bc0b58c31022a0ba2618c10518160fd40b386fb289130be50489f913c621945144c2d9b1a096c7bf4c2b87a60c92429c8530e5530a600884552301309e903819b03263a725a0c58b16810cce3888332984b1d24ba24c238f06415a4c2c047130922fe3c388be9353052c4d44a5d808e29725efc2dd17bd0eb639d83ac95071c1c541469b8e361a6a610c7192d81304638b96ec898f1c5c26344458d0611124b5cf4b12d509de11c8276954f0f146084a8b8d0a2a2a22bc457154d0ffe33483fe981f1a9cbb648658d4a21924f0c3c513c1302e00790aa931304a44c44c09841e54fa5eac74f17a91ca62da872897ff003cb634bfd801e4b2a5e7c00f25692f360079426978b003ca204325801e0c92195c00f06550c9e00783268e5b003c396400180860002579c57d15e52f0e00793c88ddb1bb437786f10dd60c625e0c78925b52e56007925a9603003cb054acd8cf6577a565c691246d2b1e345945495631c5c8294a3d8e2650ca519c00f214d289e38e91d094431c3c7e549e18e3a531a4efd7332e5127761ec963493b319b4ad049cf8aea4a7a4e6c01108b208cc680498981d204224c2c0d11561255e7ae900f0326386a4a6c7c920c20b3ca0e864907490db61b6836501fa57624a5cedb1c2e063c7ac492b9db6065470b491f831636ea48bc7532cf92456bb7916b2861244e2b78575141123ae3908067009e012c03586eb0de25dfa16ac9d1134a244c47589df003e01ac48f849f08d2245c40182d51256252c48a841308fe15d43458a30922b012448a494b934a244c48f89df11d6127c48b846910060b54495801f00d616440c8913312021f244a5868b26e9252e51892a9144124ae4a5859112990b560a9816b257e0594b5a868b146228844c482d5125525360278049009636b42478e949297013c024804b15963b2a48ac9151bc9247e4a58913123e23ac4ef801f009601ac2348803129a139c20984891d8605ac0c78f3c929b277c2348803003e01acb27804f0092012c0b7816b1c4a063c71a494b91d6007c024806b1296104c703494b93be01244898e0f0b0e132c48f840720de12240b784e71b49250e37586f10a3d247e024804b12ad244e47589a513ba244c4f1891793be007c03584690d2a4dd2489c91712021f2432942d587d20b52475c9df13b223ac4898943122e24043e49065257e247a48bc04f268245a44f0904b12c1244e4d289d90aea269447589d913be012402589cd0b0e255c027849f122e2534bc1894b0e2e45a448087c926124afc48949178996012402586912d6a41bc95f816502e605ac6fd83cb078e245a4abced11c1a24560338065009e06bc56648eb944e27644ef88eb130a0fa42348803257e054c774891e91d7269451389d913be019c03289cf0b62132c02c891520de054c95f88ea922b0fac1f4895691d744cc48087c911d6245c342941091d744cc48087c90d4e431c48a88eb0c925042513c9df140f11a40b2880293b349944e449cf8b0e27344ec81af139d281609c81370ec5280e0b996b493bf0124025858513a2277c4ff89d713ee273c5019133120244845028dbd03125852502c04f0096063c766848f1da5280e024804b032606446de49f780ce01940d749d98092012c4ec49df80ce01940d789930092012c4e689cf13b31644707818f1da5273e02780491e9a379c2478f46939b013c0248b00938b23d44398346937b49ec87d979a936f0044356909d0e8e188449794992192003c8c149b586b21c22194c00f065126c628592d8935353340d749a381ae427a4cec14129d64f0c08e81230a2e501a4cbc01121c644f24c8c487090a113c06d84bc931747dc05e84bd012a1ab4ab54987802254924c0c02f147925de6c38d9d0eba365a4b9c02f0182) (q (ReplayFast.packedGroup 6 0x426606b8bb8a12f37cc77a81951d5540b67928df3031e3aaa6d0cf2503123aaa613cc271c0a3cec0c78ec09b3f367c6d04135826604d47ee4f47819a03047084e839d06064477d47f19d263ca478c80e90676084c3f84eaf81a23d1a746c133026204a47464dc780923aba6d1c6b32c39367e6d1818b0312367a6d1ce21032a368a6d5cdb51b8e064c0c88daaa04f23742c4437b86760dea790cf21206e10e48114f21888610d48164de18d6a12f26c0c0e50d6a409a6b8cbc5217935866b080c901a236026b0cd71019a3c826afcd5f1bae03046b84d5d9ac2378406680c71ab937866b980c11bc1358606480d101863582006c439001941de7798de9032a3a726edc74b1bb537c60c78df0a0e738440c78ed49c4704dc0958e22a0e3012406a80809e8f030c7084b439e8e41045a18f4e9abf03240618d5e97831d0c5e0506d835606b404050698b223ed21b8c67d0e1a0dc2833c65f236938b665587152721387e7818f4f03123b526d0cda11c5a063c70f505fa6260ad282bc04f088e020230ac6150c0a2e82829c2171a91413e3a9909ca09b09740534fcb809a3f2a813c4550b4612f280fc0411b71407606280cb1ab9405607481189dbb3b7470e4fe1aa06059a7edcee1031e387276ec18f1db93f2e643802d03720caa7e3c5b70cba1c1498783289503011c5404f8d81ca12f27b6c51502493d8639190728a9b112c28781430a993d5e0a6952a9e9b10ec8504f47a07a16348204f45a1d6003c4da4f3f801e0c343844f3da35e0cb2773cf9304223e9a772c6770ac65872004c041091e10d40044e8f84425a42127c2e3049d33ee39d8cfa9683130c5a04d178986345a73ed04b2b5a423c01594949bb3376477281951d1d371e73e8ee7031e371a6dacdb5033206340cb8dac9b6b004c0c581891b6926d628289b482433cf409081891b793cf677881211bcd3cc66b1848f1b253c466d4848f1cc930b610c821d1ed117fe2ff9209185934e67da8f851fb234e47fa4e918ade3a42786c5f928b13b8e69097189da71a94a214df9818637e2768c4c9248a5a5a505c3c904721a1450583a49d9b003c2d98755287d285e0ac8a1697a3052c0728986927708fc2d886930ced2276382893a8f6322742b984c31f164cdc48088ef0f6244d49a9489d8ae60fac1f4933711de44d444e919902a62b3c9b08b16910b15ccb4990f1246500ee11c803a8613003c184485b8cea19ac2bc959a8dfb0f44aad41d5825e13dc29b41d380922f42003c9890fde1f8440881d503a6016c003442189ee04bc023802f019a4fe444286fd10b6180c210444d809e1134559400d902a216c006428f83720a3c02685cb219230ec1334ecba80e51d2763c14d0a8d3b163c1973c932b1c444ca4e798d623cc2090c18b0241370e6e18ee3031e39e2761c4c10e864bea75cc41b11a621e48794dcf82223a640c4818f1b9d3abe06c80809d4b172ca234aa58d3e2a92751c04b009a0d8a750c8970b2d3a6e83181f49d230564b6d93248453013411480809ccf08e4bb94e5d8e361c7c55a4825904a0dfa729c2d3047223b271fcef51e061adc7864e3584b6362a714c7492e021dd2406c6630cb62032713c5fb0c3538963418ea09c1f01fc03d85469c1b0a6c8fb867693b71c641e389da9c0f0b7c0f44dfb917e22326f2d3711d81376e00783850eed36ee1f7950c9b4f08748de4a0188da2802478c59911e21e721c7c075071d369616d8385065136762fd9342967f1c4459f42ad8d6209241f6820926c257d404982ac9af743246a1909c9adb08bc11a83289aaf4bcc52d4d5392fa2e722f2c2cf0bc9350e30e97609a73096417a8a3a861f0c3c0f34d378482557a69ac4531a670ff420940f78ad603dc0874d31846208b413c4d2f8d121aac3644d2b81d25372694c02f01961f524a6c3c71299349e828976e9a43193c32596fc9a3316c439187089a2f4a1c3284d0b8ca21ebc3d8889126a922c611088b09a031a4cac14cff85b60c925dec21f177933de0a4952a99eb15bc9904bd784560c92576d7751201194648387af120e19443d84ae98e8e187c371c7230eed19462b786a70ca21cf4371890703ea2f5c576858b0f52211c2a88ae90b0a23b480583ed16612f5e48388f90ae24d3a576ccf517ae33dc4838aec99eb33dc483912917452bb689988cd15d92f5e67b890726ba33d43d886a717ad33d6483935d11f215c467a4cf7920e4d74bcf913316c933d689987af0f621b54320879717ad33be29284f895db47645764ced87ba2a6a4e5c57308be2144b1b86492b2926ee09d94f082a306ac0a849958a5e33da4c7c10d0651179e2f3909c92ff039c97b925f097925668e482649273189c36444ef99fe13bc38b8cef10e244d48ef898e92331a04676490f9f1e3e0c2ee8f6090eb1d143bc4831845a0e3a25dc4bb24e913be4dd8cff135e16bc680899b0e2e516c4ca873f0982272c4bf883109de24e2418c78319ea0b3c41844ef935e516c4ca8717139625fc6858843121e00d405d84ef12b24bacbea891889df003ca2d8995098226bc01a80310e960e1499987770a4a17e4277887522fa38cc4c74d0b89821c5c3c18035006221cc416964109de33d4169852512724ccc4ac49cba8b6265439f890f02ca32dc4c7962312321a94a3d89ca9a13106c8154d01878600bc019890f1336) (ReplayFast.packedGroup 6 0x544c1348d65192a16c405d94c506c225447bd820d115e02ec8de8dc10866349264ac057217e15e4ad983b10a8216743a2878d10734f3c2e2c02502cd09a64ec822f1ee24154b0e82690b8a43247bd4807818603246b140578d6a015c8438bea8cd70cec76741c38766474a0e0ce09031e3b2202bc1c1217e19ac0b9874500ae1dbc3c686b508b2151ca5093cf1d8e383c88680910ee653f431b88070f6e16042b0816528164ed446e81c305be33447034807a76a309a335c0b5038112062b0962883831d1402b876f217e1e3435a84590a8e52849e7877329fa3b1c21690871c1e16042b085632816489c6ae866b0f6e0ed4b5a84810ed21a448618f7b0c6e17640e090c905de35943ac8e3120e614d48168c2d06fe325441d88390faa201c25281a88cd7489c61341bd8cd6196c13e90b1037938f670b818f1db5015e70791b5217e45b404890cb0e8a1e3435a8e450b0249542b08f7d001e1c8c3b8911d257e5c740f790af1b92015c71e4f7d9c1e44343bb93cf236e053c01691e90a8d015e02b8f7ca3c34f3c7708cc4a2db432c3a290bf0f1a46d48b68e0f030e0ec424284890ed2391434a88b907c2003c24d51d386060f8224dc49b0eed41ce8398f4ea36f1ddc384814f280542fe85f85790b3e16748db91d30f6a4784a8881490a9611447428488a3c31e342a08e4523ea4ed48f2876f23c233e28f2ce4523b647928fad5111b8547ae06f80b5059147962448183082640cc01495faa3c34364244818306161c248eec3fd09a9476e39186912b0643649fa8776a3a742fc8db81490b3a167c8e68013276a47469c984888027544400951cd8d6656ca8e4c131237946de85f859f236e4ed46e188dd25b139068c488dd1c8146fe7a5960ea373122434a9265090a119c20951b7a17e167c0bf50bf8d6a421c5f590bea36b11a42c051b1825204cc75850bfa10e383c35a96cf11ba4b6485f80b5059246c4a968e1ea363421c70786b5217e02d416480ab0d6615143a2910d0f1a16048378cb9276a1bc426884d30cc61a443bb802d1ec611641028638a17f421cb6790bea35f41bc24496b509a2114496251a99722469e5af84c716f5308e38b8c22a17f42fc2444e2798d62e8c5cd8b27153e389c52c501d819e40728c1d1830301464634c827ea31f1adc808518382fe02d41f051818cb65ed28b6d3e50f7545ae19e833b1f9d0cd67608ea7066a3ac28aec3c9164145663bb90d906310bb652783cb1529070e0e082ed03860a9a781ce111e06065476a492b92563c22770c0df1259387e8578e3f0312387c6d086b71dc145568aa8ef31d3a065c79d5155a2aa3bfc0c88e88a2ab06349385145a28a391a8a6c59f27c1451673a86b71cd144fe0c58e049bbb32d46ee5033801e0c443bb4dc99b9240ca6eec72107ba33e26e4cfb90d6e410a6dbcddd1b92062c0c48db6a0ef3ee472384e71f613a668578e3f03163842745ce3f031637ca742d3b51b8741dc6e18dd3031e3a226ebc7090eee0c0c8eb4dc3831606246df4db19b86375c0c581891b61375e6eb81951d15373e06c892c9b43368477a4c959bd23cbc7a4821d0011247e7428dcf123e3a62054c0a9192942be8578f24a27b15d42b78b84a2572a2454382951539448e01891bc9c8b3d2c68f402589120094235955c9c7b0f8471e8a9f151e2a443e08a9480af0f8472286b700ad44760b285809f8305ec244409d88d60272722cfc11c89381e1938e07064517aea2c85eb211e2b2273fc7050e0639fa88ccc87064d445e39a873316e1444e54795e71521443603580670a8d38c60218e30a1cb01fc872510b80d6019c2a550fd808e010c74a50f980f201d42a550f588b218f4872c07b0a953a166e78e84a1a311441fe958ca19b571c85450cba10e5b3a860cbeb091142fe67b817ea16701fc9f550b18cb619ac332830904f9371e1198dc6a15b04dc87250a38cba19bc13f4e238cc24b7a710c65b268d107e38988d3083d17ae93c85ea885b388c7104275889610b2134c26904e917ae3c6963b28b243042f547698d3212123b3c7670daa1da27f0c239299d3e9652b8a41052a291a7b8d5051fc13d8e35982a69c8b3d8c7d282f91c893906359924880af015c7b88e4087df0fbc9b75013950e0f2c5204fc198d64e727bbc6612cf5395e33e867b1735393621f8439202538de71b8b669c7b38f47268e5705f23dda71ece4d05ee0bd471e4f6b8cfa519438c872a9c9b3dac72682fb1f8137b60238045008237b280fd3a9045609ac94087089d1b008c8514d7388b245526b0cd611ae538c6023901e9c433a34710812d1c612ade55b94db173142aeb5a961c9ac3033c6b04d739ac2034c0658d729acb00c4019802f1ac942a6012961ea14f164480581911db136ae1da870886af036c5f541c183820d5c1764949886a2522009cdab0025428e01381669593198c5644e7f820630da73bc5b52cc52ade3058ab6802f05cc0b780169b5f010c6d74dc99b92063c73f4df981a2110c8de4dc1806a03448514db581a237e2009c0131b6a37040cd8e76918b01a46634017802e2312711c1311c45429604c802ca14710ec8de50a184b229421b1c3f306c53c4e0b0802c8fcf25cc3f393b89b5f01140208dae9c5f01341128080802f005c17b82f91e2523164628e3105ea38ba7bec59115293dc67b882f71ef9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d243bb8519037a0f8402c82e0837b05fc0b1815f00ca06f4bde9030837b571434c8519282e132c3c78c7d081e2cec0de40ad8d6a4f7429f942b02fe4954056800f0e4619e41d886b506ae14fca158749224e16144ab46799d1a42a41f081eb2c0a3932056c6b506ae14fca15817f0e9219cc4ec80ac8ce73cbc0bf87491d160ec42828c26815b1d243bb86b506ae3cbc29f942b24aa0f0c339878d015a121c8c086790f7629b43f891a9227a38f2056c53f285605fc29e86b51e5e1d241ab925508ee02b4280850b061a309a339c53f285605fc74687490eee14f435a84bd00ca0d5c79792550b0a02b42438c630d320ba41f083291b4a53a4170cc45184d02b685487490eee54bc9e0847715d210a405683e1065236941708a82815b02b413e81670ce64f3a74dce9b074d3546280906f0b09220e3b78f30863743ac282800f06360f6418587091aa2220c5344f31a8160c2c67c4f2f9e961122791c7230c5e1dda787c913143615cc4ff4edd8dd65bfa764d2990d3209f41fd86e29d3b1c343954e99a0fe2e42745c7912629301e2b78c069c9b1a647bb84869c7f10b471c8f2f1e9e3a7479d90fd1e9200c410e80d3066e10d48734e3188b21dac2a54e2fa06a4f7c7dd4e2788a246e26ddcedf1e16065470d45bfa86a16fa462c8c5250136d6882910900793406a4c928106c90aee15e82bb0101160e0b28582988b0ed41fa4beb845609ba0f0c1e11a011dfe018909a8c2b2e4c5278b1d2ec62b52137ce0703dd07067ae8f0b03123b7a00bc017038236d42a2814904de07040ba8e268bd740cc8ed95fb0052104a23dc5ff29a90aae8578e3f1d323a2c35b85ea838307040a182ab2b12005c15581c102864b643a887b927265822155c1c10286185400b878d0d6a1d14911811f27ae196c332802901fa03eca0397471a32003cb0296091c9a4b646dd9182838318540e08e2f002e11ec15585a888f736d430a81c10d6a42cc8f542ab88e611ec90f82870db9070676480170c2a36d471782ab25361ad413a93b517d638c464a90f508f2162c6f88f5d03821dfc10f80351eba033c6224ec9802e18546da8e2f25361ad42d493ed276a20e2754cf5d038241042738e729c5f185400b86b5016a38bcbd9922521c938be30a80dd029a5b3c2d180171c5e36d4872854b2a6211443a896090f7138be30a80dd2d9e168c2c5801725361ad46da90f50c2a4ed400b929b04ea451481a8fbb1c5e1adc10e8fe69c5f00c47188f21236238bc81a4e4d88aa168c9f34e2f95ee580470cc0c701a637ca155c2ab01c216a230ac0171b6a18540a192d90ea21ee42a584512301185630a8e270d6a36d400b929b21ea151487290f90b520b248a888dd243e0a1c34c90bd05221b7437584712cda4a6c55b8df08c2b389c35a8db5002e4a6c87a8e2f04ea09bc09385a9096a05fc9138e311abe162c94d8e19192a37c47ae821f0c2a46f2717cdb50a89389e6da814d2a12474270cc031005e359a6f8cedd1eb5370606580cd1f690ff61c28da506130c241fe86e289d3130c274466b8cd63e6a371d60527821b8a6dac0172449325664a8f229b574f949114d5fa03a357a69cc5a327c9349617b8a8e992b37c47544c45a37a2546098812b1c551dfe21f8439202d17ae0c58e18824304847854017a17e005c0b78017029217ac2a5958912a117ae85f801701e6052408785eb19ee151c308c455091117ae3a285790b3a150424480251c8a22e45e78166861b1e343db830c8807184479a430d8e120ed4b0e4269861a08bc9e5401784d24ed435a90bf002e17ac22c914d04d253f43c685452216439487c952d21ea162c2bc859d106e4d148c486af0e9a05cc05a82c908061dfc191842d1a721fc41908535038230b46e047f19eb238e42738f408eff46fc84782970bed100e34893c70b922b2423f93cf1dca100c62287088bd709a400b86b50bd64394b8e90bf0efe16742cf94fd107117ae05a8269a17e17ac00b82688bd7005c85f86b50bd6116487a914d2312061c1d887f10b3a15123f8d0f50e9a1abc2d9878d0912171c84787f08b8f122434885c7215517ae00b86b50bd61674a5845eba17e005c64a85eb030e12243bf85791a4a0ec485496049a4b42fca7e8017184e32568a6895188a212222f5c017217e53f4348854521ca43e42c585790b3e16742f581870912121447984510a96053c61387b50762276474685cd192a35940938e311aba1ad479088390a6a41cc16482511a4a3f6c1108e8f1a9221ac4a84d259aea3c3c6a44c9591ba082a4a8cf31094d25267ed8f5e8fe31164abb477f802e1512134d0f9244d024675581911f5d015e3da8daa802f42fca7e878d0e8a015c2c585790b3e16742a0854304d202443e690a902ce05cca89810101fe0bfc68c960512a2391405896172c12502cad983e30122059c0138173179a07b47b8820d28b24ed441c8e2f1c7610b47188173002e389c6da91bd129239347f940179c72005c3bf84e70fe1254600d87730ee2478241cd0af1fb640b435b90728eff005c3bf8a9684d3015c2a0859d0af21d1485f878d04d21dc43e68e45107122be1d88c2684d31acc02b859f030e42fc02b85792b660ec4854859d04d21c8cb02848884d3015c2cf81870e8a1ddc02b95b30b3e42fca7e842d0a8615042ce85790b161e3435a83b12152) (ReplayFast.packedGroup 6 0x2fcc538928d110a1cf40a9936116052ef69d188ef226a2e042ba8bc72d2606348bc45cda4aa01bc1e18bbd282a054c5d48bab16462e341f485cc977b495403783c317522ef42b9857517e52ef65c084c316c62ef45c64bc79f1624046854bbda8de4e8a533c681098d286634595790d9e252625b8b0e90a7484c9d148398d0229423e3c6272aea2c3a2fbc685098d17364208b3128c24e8a037c06f18c622ba2e3ca19143d143e8a187a08513537c5c940d981b247c4144449b997212121efc3df032631f21efca671df906f60248dce80df1ad403781bd07be331429e8bbc839f1c843c585f72336467c118849a837b01bc0508c63037a132caab8469282e230c95f856b0a160f84914805907ea309a0dec06f0142318c1e184f5037a140428585090a0e1614893878d0d661eec148828b0642370c0e1817302e220e48548d5d08a2581434885c7061a3c844a4800f0e46173410a83e10a9e359412881270f8e073c0068f82837b02849108c95037a3d742878957201e48a40c68f0a8a1f48841f1829107fa14440a1850f10a62bdc3858bc9102e2f1a662c6372a0245bc2a74cb988ce593a2fbc293051617da650c18d201d325682090350b223d72646c67d226d31f60c68dd098c71ad4be6806e988b0a1c1498676977b0f7c9058637177930963a4853f0c292fb67aa8ed9031e38525dec7210a9d2d3e5a78bbd032e06646df4bbd9ba6066c7444b4f9c0a3b040ca8efe942f26d46ef8e95032a3baa4dac9b51b96063c74049b5831606246dc44e982b213a2037c06f136a22be05d84071a3d18fe05d840727ce11221fed7a31eb901be03783fd028618fc96895910a9e114450b883982e6122231fc06f07fa050c31ec4550a9d0ff603792d100de1ad441c8459136a5404ac8863f00f6052431e875307fa4f94833817f0b8e489c4574839936a01bc5a79501091211442a7814902fe489c41c4b4f82e6387a542ce2709112a0e0a4854e94f3403476d819b1c2d285e70f850b1c5d26d603786b517d9214ea0389b50239205e34f8852815702ac40b436d8e0e0db24b7cf4b12dd000e21a80028fe70f643f948c585b623124ecc56f1a2d26de1f38a16932f1e1cb5549818d0238b24b9c34f1e79075621b81d492bf0f947294951809a26da495c67d1065248e0208972915b1cfcaf74883825240521f7c75107dd20a63b9950a880b119c20247f1827e452a0f0c62f03c11d96060895e8cf33a8c4cb46738d1e1d9230ac455124518163878a788bd71a4c63e450381922602001c0cd00050ece0698bbc80ab1c6402a435787b2332218dc78f19710c3e3a98cd686131a6465042ab8cea32320e1cf1f1d4e063c6f740ad87d23a6a037c0ad0ee601bc66292550ee21d2415584cb0a32070c0b9906e85c3463c80241c388d246bc3b481c2855702b43b9806f198a49543a4830902f24ed405a817305c20aac3c68b4d224e474a184c06f015a1dcc66287710e9214fc29e93e50912419c18487b90f7614045a6950f115a0c0c1d78e772b190c26056877305c201be29e86b527ce14fca1580ad0ee21dcc3a486b500de1e3c26588c306ae4f742858f2f061d01be797853f28561ad4037835727ba02b4912878d06121dc43b987490a020c3e24d8c2686131dc429f8c2506965d2a037c53f285602b43b887490d6a0d5c9ee81bd00de0c4467c406f815a06f43b8867300dd06f62c28d5480df4954056817f0ee21dcc3a4853d279e06f438385050a06252c2c2817f21523a341908d5f0ee21dcc7ae89571be232544a88ea907ea0d3410f958d00de0c3c5f882510c0a35246be85dd1b2507ae33e84c6837b1c246eb849b0696309a056c0ad02e25054056817b037a391405681bd02ee05c418481c10e9214f42808fc120ce220c2f541bd8e9202b435a81bd0dde3d2c3bb905502f643020dec0ad02f602b40bb81710d6a0c2418d93dd03821d24056878d037a05c429e850111061ddc81985eb23b61bccafd802703d639349af83e086370c24056817702e216140e043098e9202b418d81bd8f163772056c1bd02e606f40bc80ad0a0a3a12056c3b3037a05e405687490a7e14f454292551c8a4ed4155876f1b8602c404083090e125d2c3f882db23050ff69da81731b850ece0de8173037a142c0bc8e8486131e443808d6d230506f605687490eb20f0c7229067091206f48d796b51186555c34a86990a16505c0b683e105de016418483f50cf20fd42168d610c2a529c3e98c2d20be363c12d8f80837b02b424490671c8a1d2429f9255037a142c28283b307fa0f843f8876f1c5d1fc69a4974a87fb003c1fe974a876712249fb8ec8837b06f40b695231b7606f40b687491aa2449c92a853f037a06bc056848927ee0ecc007872307c253b441443b3815a06f40b692552a46419c72283c3219e0b2c495913d163a2e445bd8b5f02b2272a0dec0ad09124f943a4817f037a1c8c3b7960521520ec43dd82e18b0a38ba0dec0ad1c8a14f40129067037a05fc24487490eb20f0c3bb93cf02ce0f4c1ea83b107663a2c75290cf0a0a140c170867981223c92170ce3f05c229a482042e18cfe2d3c85391a8837b02b43a487210d2a12141eb89d902fd02b629e86b527ce3cbc92a853f285614f435a8357097a02b4a0b88c30a1606f4007872307c21a64ae294ed239506f60bf9557282e)) (q (ReplayFast.packedGroup 6 0xb3c41f4beb89ce39b2133c26717d535e66bc8f791c6a3eaa424c849174d36e63a383fe9b4b003ca1f4d8385ca0da26bccd791b0609847b34d7984ba09646bc4d9383ae0c9241cc68510712c3614a8b0c9acb198c1534d5d8e62507c3b0470f8e1e1d826a9cd4f1a8e163c6534d518d3e44442ae45e58f121792696c5270a5e2dd268bcf39200e163c8054cd7859e02b2664c3f5168b0b6c1c293310e965da2538c5f92d322a421abd10f14e231dc5a2835714e22db458e8b9317222e3439d869f00aa2a545c98b1d07d22db45db933315aa2d4e1fa96bf25fd29d653a8b52941f283c820435794e231dc1ab4c7d848e0dda505c90120c21f245054357968a29c41ab858717262c741f48c7d1fd20fd435682bf047e04542b393b52be531f65c98b1d07d22e445278b1d218e054c65e435797222c744ff83c9149e2edc95f8c7d0b0e0d5a5dec38d177931f61c6838b1819318eb428324984b2c3c3ba4c0d896e12c40404b45968a161c8204c07843e1f525a2c587141d2ac6804858f1e7529d65a28f530b1a3d3a538c57f143744f474c488b88be222cbce4a1995260f2c5264a0f9eba163c81e4a0d8e96473a504c71b14a11f1e31887c692b31a0c11c81cb12b241722bfc57f2081280e3188c0693ff2e4458e83c71529262e2548ba692fb2e9c56d8373153523664fe8b1b15a607945c148b38176101c05a8448910b0fa4442463f8ade18fa442d43d20c64d7231fc4c31dc5184606d898a8bef053c8af430da05641142ee8fa2858b3a3485480f921490a260a484510a9d073e22c84550da106f62288610815302ec21f84331a59018e5678373151d00560318cb50029018e031853d002a52d42d883c3037a286c507868113ae131c05489fe837b00540e7853d296a14fc3a4866d0cba1bbc0de948f125906f6332865d0d961b3c5068a7480c714f400a8063296a02a68b281730891018e00a8063009601240328f0f2d9e0c32031c289002a1d2437781cf0a7a14fc67180632b32142c2fb81bd014202a2031c289002a018c1e1897d18190a2600a8289039e005429f853d058a17de332865d180e1b2a186cc4918f6063c65142c58bee353a144cf0f1a9d073e00a853d296a19b432e863f08fd005600a979f039d005616281cf0512505c00a42898afa566200ac30d039e0afc00a82c50e920f8400780590a320b2c4428b1d149e0a248444885802a2e42429d17f2ac10b160e7979f061a073c00a853d0a7e0f0c4d282c518c517de29f87490a7a3c3c16283e1001e3094770868b27ca301c36441cf80de2e3400ac1cf07ae00520e7c015282e073c00a830d0e9202842fb8cd32b320ec414887218a16370a2fbc585227a4102287ce1503163c1a1d7d02928323e820e7c01507ae0054a0b801507aa00543e6801500de0f0c2928884802b00543a481cf19a60c3429f95992296142c35582912dca14f416082c3047b3dc46e141cf802a08f418687490a7a1acc91287bb0a02141c93281ce847b0054aab8ab0802b0ebcbcf83af061a0afc1d785f707c2005402c83c30a1e4e8c4779051047a4d04562450f87c2005402c88b319922c9a275c2c105860202162c2c5058e02021d7c30d075e14f453892010d2a280ca0a43af878601bc5d483af2746236459143af80de2eaa186c4eb075e566428585010e92334c35596e50a7e1a2c36586cf0ede18cca16830d03a6370a1d7c3af00de2e321d7c50f07ae143c275878d0e921c843558cd32b320ebc280940b2af11c8628784eb2e5a143c0378ba917022d8c8ef90f118f9143e275955710a65e7c27588530e921e34390806f0a1e433c1658b2317020f0c2b784e912930f8c4b6450f8e42143a429c8532aae13aa429c4eb0f1a14fc3a483c30a4a2ac43558cd32b320f8c280868b0d9e252424e857510a5252650c86cb0d9e502c1658cd71412252266bc56f09d128664c18a18956301bc1e18ab096ab0fcca104ab1964644f45d48b8102b2130c5aa45cd87c62ac2275c5cd2f3e13aa5e4d063225113ae5e48b91172613ac1e18cd7282e2c7266bc3e9108233160a99414979333142e684eb282e1a2c1e1852519ae15d49d188f90f962f2266bcb27139633261e188c3282a141c0a98051174644a44809061075208dc1bb4cc589d6505c2fbc4eb0bee173265cc6610cd21b3a5e4c469282a05cc72885948bef2ec42ba87172e1e2ec459483e114b6016427e8ae089d717dc1eb85cd0bee13ac5e48c0d16f531f61e19337270a5b82606c3c3170a4e8c477905126822fce8b48ad3055a2dfa5e4c5cd0bee13ac1e18c7d12fb1ec465c96c91122241c9808adf055a45a45d144eb87860f5c5c3852517e630645e485730e2e130c8ca84c7111a1a044398c0d09d6101c4be4bf397e614945d88b690e2e131c5818681080e354a2fbc5cd0bee5e7c00a8b7b078631f63d88b90802b0f0c63e8b1b002a2e1263ec3c318fa32e63d88b6698fb5b2444888f90ca24e8c4e5c3e9164d17de2e6979f16d20f0c5948bb1170e17dc1ec815915420b3c4e54c63a352293c3428b908bef2ec45c385f714b5301e3458627161e12dc058849a97e715d46034bc78d1612dc05894050d9d22262b78888977b0e2c0404b038986464cb6448978bda225a538c06f07862e045d5908d1645173603783c30a4a49542e683d5282e22165d48bab177a) (q (ReplayFast.packedGroup 6 0x2f443bc401181521bdc37780110eee1b1c457401181520d4c37b86ef029e1dcc1188361199e22bc22a80e70022185443080bb080e16c42d98be70b8d0d8622680a90e0a16c42db8361065610ae9bb818686c319743778353015208c40a780bb080e1bdc336948f1a3e1154008861503a622cc2d882310592053c1b782af116a26b449f891d1a462a9c4c140a9889a1c140548361064e0c9405d84070b6216dc4598899021607a40348c3686c3113405480bb080e112432e806d0dee19bc38286ef0eee52ec13d8cad06c205bc1df8899273e180464d8c8b031231ca1b0c0bb0b62316c49f893d153e2a5c60a8c6b19be102c64d8c5d1a0e44f421540a98176101c68f844901c20d4c22a86650cde02a48d58bbc81530d4c3b980bb080e1124226865d00da19bca54827b0dbe261c0b79165015252a42f140a986a6053c05d84071a3e11540088987089219bc32e844d295209ec44c860118e20d84382816f077e1dcc661806d006a16cc2da858b0a76546c0548ca7237a4e7c0958c72930f0d4c3b9865d0cca1b2c05d84071a3e112422a898727cd178e89e85e2930f0d4c3b9814f0176101c68f84550022330c2d985b50b1614eca8d8a150152329c2158c6890d34e7c68746df8cde197413d80bb080e16c46838cdd1a9632ec60090a08bc716c454a8b91171244e4527444d8cba113405d84070cda05ec243444d8176353c2738c68885702ec01a808f2391005629d801486a744bc1a99015143a19741a9817b00da22bc0709165028e341437b86ef0eea46846a98235130e11344348cb113d63c3c551439d963a293c1e48b9086a70d4c36f8d5306a622bc68281870b621bdc37787750d8e1974ba385b70bc60e7466a842b17e222cc1744bf18bc619bc382865d065609ec6098165182a16046a089ea8dbf197405d84070cda05cc2434353915e341469f817f196a03848b280bb080e16cc5f88f0f113239fc0a08353130e1b7c05d84e11995405632e816f0176101c33684869a0b1bdc37787790b561bdc2d885b30dde1dd48d084b324a5335605d8d0509ca3172657c983127e0f1c4e44cad99aa32b410b8caea01708bc1924cd5995a3352638c045008631c27bdc9ad138217f44d9483780d601a441b4f438d563dea2f0cd2d20750cf62f08b64866b0cd419b833c936b36dc21e8433136a3d0a15cc83b104e0ae2773c78f217139467288ee69baf375c0c9818d1ba53e662c294150b0d3c9e715818f1b5112aebbd9726883b10d420e9295095539ee7cc916b1d8117be2f78f268f435a3c3d04dc59cf6063c6e24f7b8da24fcc3674e8badd23a2a78ec06f002d38a63ab836888533c74214451d8e92146c7bd851d009e38a44a945d58baa40ba803c5ad1bf53fce10a8a809fb73e344fe4e63806200d47314f939fce39d417c8f8e867b0cf47c94fcd975a2a7c1b98ade8d6f201c7268d748bab1adc81f427d8baa09f27e0c74927d2147a7d5d5011685198e33191c69f2f10dc21e9016837f06fcb5d4f5b971e3d6c54a4f8d8e621cf456e4f7b8dd61bc428e427d847e3dec13e4d3f817631942728d3e8a1b14348ea4f7d8d6e12b27bdd32d21d20a8a7b3c53f0a7a02027b0c61f1ec13d2e7a58fc29ebf090462b409d8406027462b4f5b86e62b527a9cb2506e62b12031c06316c93d2e72c82f91ef13d262278f8c871f01dc1c741bb8d3206ea7a0c14f0a8d3cf60e5868304c92eee5dd91988d2f1cfc34b4ea18bda3a8279bc2390f12595257cc29515f137ee6fd91989e63555455a49398d0e24e2316c7230c5a497a2dfc67b0b7d35462648d509e5f21bc2564abb97022df455d8b829e3f2a4c569837317052bd639d8af49dfb12cc34584849df70afc356944c97bb1ac4b444af58e7a2bd21a0c34116e92bc6578829517b93bce569829517052eee448890715dd2b965dd829515c924ce82089331ce52fa634787271cf906d60da8be89dd7003c7754eb785b60ca2312c2010c4a3ada776c70d0ebd3bae5de87789dc70504a044af58e622bd2770c3e715a53b6e0e68bac9db32bbc87d9366883f0b3c20f4ec984124e9245fc90312025c5c45f4ec58c164d0a1d6c2cf07593afe2fc81c72a8d3af665591a30f310dc630183709d53044427f4ea789824f4a752c7191d893a8e3a3872328893a6e741847e9d331d0c16988d49d2b1ab415f95e09d1711a493f4e899f9a3a2475f47e780821f9a744c33b1f2d3a0e33086690d913a0600783270df61dda729c6f10df21dda170c2e11f5d208e04288229ca3084c10e8f909c9b201c0608de88d8b1b1462249ef801e36944f7452f98da15aa0d2c52f03491206080848084df09bc18b81ee8b7b2adc5cb85bd174d39168518f3f04f138fe11681e69c3f127c70f4e3d80fa01d425e4aad8a5e149c5564e3596ee2c641e38a909b9f373c7768f37032e3a5a716cbfd21524462713cd3104f2380e18a83989b7b380c6f881971b7924ee49d823f295d208e10e88229c2b18ac31480809b9b373470a8f36994332847ae4e1f8a4e2d6a70acdcd1dda06646f1408d810e02346b14e03833237c2700c0e5213d0276125809c9be3380c77e81951d7d377e3a58da49bbb0b6c1934dd79de637a40cc8f3a9b67062c0c48db29b9f3af47414dcd9b9a3bec0c58e009b9b06340c98dcc972b182c5ca485d8d021c5442e4dcb8e32) (ReplayFast.packedGroup 6 0x1a2c92a82711b96375c025801f0036013405a84c5157a14eca96876f2c0a0da423f82e305b630541f08d409baf372c6de8633096602c46294dcb9b7a18c4319862724aa3bec0b5906d02ea05e49b0801f245e4e7c6e5801f2a5e5c1a6e5c59f2a5e3fb47fc84e71cb536f6259868b0d5a1b226dbcaa30ee2053c2a54da5a13a06e487696889b470a545d34d9f9bde0cec6df4d71889e57126a9cf352ba63be489684029a9f285486e4d4b8a76005a6a3c579215215ec2134d41ae6a158c0c041bf857e08fc3c68c6f0d561b3c6198f63041602d40df4607a3ce319220bc4170c0e4dfa69fca1502491b7e28080168d4b3e64a44435386a61b7a2a9c6a50b5e117c3c4868504723f8479b944b11de154c5454d2382b2130c99e4d2187ae0bfa68fc5270ade21fa5cac15313b1288e3988b95144532d609280fb19690cc62b883309a1f08e416783c51d21341e398935d1a0b4dec8c24cf98b5e1cfc7538e32883f1ccc20f48bd8b5a182c45e487f91221f2c43f94b70b2e06248a94cf3893e22220ecc2df03b133ae45981028f331a143cc4ce3930627241e4891c922b2c7c59289151651337e55183909443101c510447788ee11c433b4cdd96360f24526419f833e2ca266ac3cb14b52d5e5ab8c9b157d32866508f0a999f073c7a1464f89824b7467d88790c9e492a666c6f306c9332e3a5800f18ca5082602c41b1da12d2e1e38a9295ff2bfc60282951695330e00795c081d703ac5d04cbb988a1b3a65aca6b28ce0c9a43ec68d10f932c63438e150d9132b61e38ac496a30fa45a84ca79dc22c6a652cbc523ee4672596cef316352bee5a38ba7052a2bea0ecc1d906492b965728b2c99470f4c5fe4c9d82ba3c4a64dc1590e2e0b3c1e3879f10a223bc32b973699231a7cbb54c8baab62b6a640c11715bd231eb8988c685430a846194c7d8e92003c3bc83030a3100460088ee68a1b00442864c7b80223b8a362c0110d8909be008826e98e70044a8b4c7180223cfa635c0111bbd27be00889ee98d3004463e437780220dda633c0111b49099e0088266858b00441624c4580223112632c0112a313176008915898b700447a24c4b8022368a624c0111ae130de0088ee492e700444b94c338022383260bc0111d950a3e008828e865b00441964c15802233e24cec0111339304e008960e8cf3004433c4a7b802229ea308c0110c212596008896480b3004402c4b4d80222d3259dc01116751466008851898070044b0e42d180220b42600c0112e1d0266008809897e30044b7d4be7802242da5e8c0112ded2f3e00890b4978b0044ad74bc180222f3a59cc0112a0d2c0e00894fe95e300449e7431780220c5a551c0112a1d0c66008831895070044a9c4a6d8022553a50ec011291528560089406930f00449f1495380222f1249ec011281922fe0088a6c916b0044a0548b380224362457c01121c5226600890ce90fb004478b48698022431233bc0110ced1c260088708906f19f4bdf47a38e923baa3b2caf116711c16761887d1c650cf619e8ace8e0746645b341e583ca2e9a37bd0fb03e91bbe34594808dbf22fc84846c78daa5e12339c1250246008403a80bc879f1ab41e7437986f22e9a337c3eb290d015e008878d00ad19b68968c2689cb367c2728db683cb300c57d81e5168d18f6399863c8ccb49b4b1b465d973e55945cb464d91ba2b6a06cc01101b118f634e9770883f16bc301841e8c4b0d74bc5460187d62b7a1efc60107be3bc40cc8de68c030f7c79c45eb8022545c1fa45e38de630ca2e3c3e31bad16ee2218f7c8b6f0f1c6e545b582a636f2297c52f228116ce2b78b028b631e3c2f54457813e3932226c2d325cd023e096808e86db1be41b644498de24342214c6b10c490106020876488431c4c3394389886a1082004c0c700110dee0188f4c86a7193469040e78de2254a05dc3e5178100ee342803a811f084c1bd4011811e039c0a68353002218f445740a9827e50aa047c0110176101c2d885b30b6e023c034804d009e20dc0548c17194a287c64e88b303d102a604780110b6216cc7bd80a886c316ec50f40a98022023c41b804b009232040c78c4a811f0d4c00880bb080e0d8468f8455150602ec203889911660d8468f84550892023c1a980110cba1bbc1c492e50a9e17e40a781431f8e39fc67181730f464e7c0544389802202ec972838909ce319a047cca3011e0d841a980110176101c2a2950125ca13d4214808108aa347a214c0bb0712352c21f80350b6616dc0938149029e050c6328cf318f603a41108925065e0cec1058ccc87130044675436186a600446a98bb686a722bc0738d4f0cda19742d985b50852167437b80110176101c38184e718d20524ac4852311321802073c0bb06c2353a036c0e708aa31fa008c66d00da02ec20388af00ca01ac1a980110b4653941a98011115e168c32e974700da0124025816b22ca3c3c6488c7b032a312214fc3c9053d0d4e1a980110dde1bdc3ba8457115d0d4e03689f7002102a605d84e718b901b61a98c1507120044054814d115e039422a80810cba01b437b866f0e0a1bbc30a8777045e11321c4c0110152053445780e508aa02041a9865d00da19bc5de88db045a30541c4444d864a0e2613d886886c313846a34353802202a40a68015115e168c1c440a9a3e6004445786f70dde)))) (q (q (ReplayFast.packedGroup 6 0xc673819b2a863ebc27187df1f6e1fb4b6792d111720424a6e82ef1f4e0e3c3b88aa2826b138c7db4089808a022479241318292544453580f121d643542828c6681270c2c38440918a9e00542a3408981063aac07780e903ee3bd2041c0831c8e00c409f800319ce42641908df301222ee4aa2942b017e03741968fb51b0a3e9c09980931dea46341ae95431ca21f7c0448e8f1f6e3ef445f95008127000c84c8bb91be603746c2895b0106391c6738091000655141968fa702662ee409f942b1f6a02fc84c832100621fb474794f92cd63ef47b482ef20ee172ca764091800642646f980931f5e04fc8c68090812704fc0018ce7012632fca15816b02da3eb4098813500b2443c9cf814184f23884711893a826b3ee4001910f143504c617193f70771024e7d7809183323bd2041c00301064264048809306b60a8a049c0f1259102461ac8a6a8113030401791c32a85020e67380f1027e043c0078a6d1f75000e044813100063aac0d88e470a4a020ca8840038112024409a8e47000637041a540038b1602440a08fb901263edc09a8e4709c23ec47da8441028a3bd41c48fb302ea361401780870006028c6f987df0fca012406b8d592b0e21bc0ea820d095a185c8ad8fbc87133ee40498fb7026a391c2708fb10106423a1a5c1751b0907de0b48e46828305a472381359f72138c098cfb70127167c7dd40918b423eea041cfb719ce0114792814501063aac0788a6b21aa43ac63385131f75022e0f18cfe8107011479281691dea051427a8111025e065c07790971f763ebc2bd808b053654749da8021010636140878dc1249a028c1fa87df065e4f42045c5a101133c94022c1a3008a368481681411d563eecac08fb5026a024c5fc8043012204c46728ce11f7241a48de81f703520d2c6c2880510122fdc42f93270146129c256867f01160224b3286a12bc90d2e10a829d1f2107de02281a3276a40b20a0c031005e391c0b78d84826b110421a843b1f6e3ecc7d8811f8a0e423a022cfbb026a01142898517023e070c723411f99ce29ac63390ea808b068ca8880451f6a147c09a8fb7008a3ed41c4951103ee047c0a08e47024a0c846f980c303263ebc1ae8e510696163c7dc4389887a10dc7d88fb307f24efa1a5c031026246f2022c1f7023e01d40228faf031a064c77a92271be5011609a8fb70882164c0fb811f02825444092813106ba3e44728804501a2448c72341f781e2391c09a81c39f6e06c62718fb8826b04c409a81b11f763ebca7e94f50a1626c477a802900420d740c58f911ca237cc02293b5017a544c6c280db1f663ed421a8502836304d47d793890a163eea09ac18d1dea53f47dd413199ce04e409b812b02623edc7d38eab1c8e29ac078951106aa0d2c37685050e11049e2c6903c80bf1614507405d87aa31dc1de8243119e076c34c913b0c9e016c02e805f016a090c1ea879108ee061c8ab930d143639c202fc0b5030e126c03e914a80bb0f5489d8243119e076c05a8483021e53bc03e84892daa480202dc3bd0046090c1ea940109061a6432788692276459ca4b88cf0372076c0d8802b045631dc05a82510b1604d4b0b90eb021e051ca7795fb00fa049c24484b30386591c31c87591b72176427a838900b603243ee80a680b7016c7968f2909c23caa02dc05b00ba378c74b8f1b2a860cec10996830fbd017629b805f00ba10f40538f191d261f7c19d968280b7221c440881917ee029cb81805b1baa07dc6d643898eb2049c2c58d751b5e35f46c382130712063c6b143899ad635a46ad803501865a2a0e1c07d0386109c97a95a48387049c1f882510b4e162427a81c31b3236442708d968387115c05387db03863e7c812800d207d070e22b8daf1f2e352437781c2826b0f5412188cf077a5004011913b22ce06e4015822b016a06ac0b4906d191e12249e081ad03560f5412188cf227608ac05a848920ae06f4218848304a2556c649811d1bda162c09a86ef1f423e7c2718e42826b04d41c48e2a8ddf084c10a8fe6871304d47328e751b5239b47348d67091e0e2209ac1350dde36642718d968ddf3d1c6a4464f87aa0ef4a4b8293852644ea1dec3bd09070bac0ae924e877b0f54155913b0d321e442418c450779120e05a83d504864eac32782ab22761a643c88161005a5b54622840f247e120c379897e8c9f0f5415590ff0486233c89d822b016a24d40d591810306103c64e463195361c5c2b9978511de44d48cc8a8e8c130f8c5ca451fa76a56040bf4475878205b4a2840df81be372c6de84750df21d243b584b3098a05ac2d2906f0b1111d66e58d411b7a18c4319862708ea182405a84c520da06ac025801d009e3f0428f82e9294a1c1c519460988ea037c6e58dbd09661a2c2d585a501ba06ac2c487c7160911d66e58dbd09661a2c2a18475160a02c43e344759b9636f431984750162313223ac0df24aa372c6de86330c62150c838853b0a4a35042fc84b30dde30bc2c4847513d225844ea864f13a511d60278af681bf372c6de863309661a2c13887450d561824a2693b501be11d462984c50ede449c6258dd78096370a23ac74519a61aaca268dcb2b3209c43458dbd0c6218cc92a859f20da05d405a817911fe311423a8dd69bbf21944b84dd799c65c1a6a0cd411b9736f43138ac69a831d2c6de86270966) (q (ReplayFast.packedGroup 6 0x38d4bcd8905057b22ec95f85212da503de9cf8b2707862ec44e580f728b638d207bcb670d4e13d4ae489051202218c8308b67057a2a7c23480b5257e5ef407b849d1c6e054c24a865724390e263c784690d323114b6940f7802606140d580f6857b1e3c9da8141057a459c91491f1165e060c0a280f68027004c0c0435b86b60d64549837d98024e7a1adc35915262a2454f893f273e0f0c54d867d06b658f434f8717151e0fa48998905116e22ecae280b5257e101c24e86bf055e2b2c13c9211152d0d6e1ad8a9106b2555c549435b86b627fc54d8a9f0f822a3a1adc359152615e4ae3955725362a3c548842f1a122a621acd39f07865b543188a9e86a729ac0c241bba57e571422780b527ba480456581ba86a30d7c62d9510869704dc0678da6865b4acc1fa430b843a088435d43058eae317c59d42f99e7644fc77f42f5830254840c24273802a31f2107c71f09861cf4166835283ef1d3c50a41f39a9e144496c41d58afa005a0d9c3f31d9106c63ab91750412412c358943b049610941878cc702364d6a052c0f9259102362d585a9113254b2041c0a5011a020c6ff804b1b86309c1d88982814b06c46fb8065213e020c6ff81771b52385c70d859f036502361cd80831bfe06c46fb804b1b7e019c032806900d6313c046817102da36a470b83fd184e3dc42b080a512ba0d445518c6707321dc40d9c4e31c250296197811707ea277c4cc408d809e382c6e9804b1b7e375c70d815913ee26842cf945d1c2613dc4cc4083811a029404183c9011302d448e4083810637a4046808902d64c744c140a5811259244e44089810637a404681751b5201346f7804b1b7e02946748088814b020c6f4808d02ea36a40d88df7003a094471f8deb05f624fa046c0831bd206cc0b48dd3011a358c0d88df7009a37bc0ea82ef062a02946f541d5ac8606ce6b181b11bee013c705804d1bde012c6df8067003a36a40d98deb04e60754abe8e1d0bba20c42fa89b283ab007c03584131b52012c6df82ef13121fbc436804d1bde06cc6f581b11bee0c1409480831bd20f0c0278e0b00d20c842dc931f0b96387410a85dd087234a430c800303871ad4bd941b384c233a2041c3c3034606cc0419643030d020e0d98083011337ac034801d016a079a041c1b3009636fc095804f1c1601346f78033041e022470481c32c8636a404187ef08f2261470841c3809a37bc0d9804b1b7e358c1308ce903a902260448da92c8606ce0d98da90386201c757847904e5070e177804b1b7e06cc6d489890fde1fac018812b03460f0c0278e0b009a37bc00e83211fe638740e18deb03e61f3c108800303ee09ce0448e0883ef172c21541f3809e382c00f84330659070e177804b1b7e06cc6d489890fde2044018812b009e382c0268def0642083c55c89850faa358c708843308f238220d9c2ef036237dc0268def062a37ac0e181b31ac6098455c880f0fbe029a0d9c04b034606ca0e1c1a30096201c0d9c16f1b8506c6026804b1b7e367c0e181f3036606c46d441b3809636fc0d9817502de37a40c48dd28367358c01781c3009e382c00f81f708ae09cc21c84331c3a38249e0952f1bd616e40d9427383e601340258d9f1bde084c6df812d064253c20fbcd6303e6070c026804b1b3e37bc1098dbf025a019c19081691ba603bc70d81190ffa1fd441e90bb0006452c2d0859f1c22384c22093f883e7007403482ef03e637ac0f381f704e637fc17b81d483ef01a4177801d03e637ac0f381c3009a012c6cf8def042636fc096804f1c160c846b1802f03ee36a444182f70ff637fc1358003019634a454084331c3a55f470441f785de590a0f9c04b05f20bd46d48dff02ee05c46e141c3809636fc0278e0b00ce01ac27a84f71c26386c61e81c3009636fc0278e0b09ee384c27a804d1b3e37bc109812d00ce01ac185883b0a961d641be41c3809636fc0278e0b09ee384c27a910b038607dc177804b06de013400f87590e960da4b2186f31b521ddc17c81f31bd60cb69e08e0883ef070c0fb804b1b7e013c70584f71c2613d40268def03860c2c41d808f0eb2442a185c04f1c16384421a804d0096367c4868dbf1c3613dc7098def042604b419089850faa37a42cf8969094225820fbc04b1b7e013c70584f71c2613d4708910b009e382c025804d06de36fc70d84f71c2637bc109812d0eb21d2c047836910760b6c48581f683e73844025804d1b7e013c7058e1b09ee384c6f78213025a00d40f9808f107607de4c28de90b3e27da0f9c035009e382c7088435009636fc1b7804d06d20b6c6cf8def042604b400c801f064207cc17a8deb21ce23147a38e1904da358a0f9c04f1c160fdc01a84350e0e1bcc0268def0426012c6df812d00d2313c1908dff03e637ac9e5901f0b72386442b87ce83e70be40ead6431b51070e0278e0b009636fc27b8e1300d6019c27a8c3d1c3506ce0268def0366012c6df8d9f038636a4b2182ef03a2202c40a81f283870be40d8c39f110504d6109833b124902262738e1681070bec4c44045aa02005484340038112000c0228f25026a020c84b80d781ae298209ace47008a3c940418089212e035c00196cf038502267dd8fb9008a3c9400181691c8e02246f99523026902267dc80451e4a020c75581691c8e05ac6c284e71f6205b47d681290112) (ReplayFast.packedGroup 6 0x5944dc899313061a7c33e83e92266431c4208905123a0f0c15e404d8032054cb24930d24ca5bbc49f891d135a260c1e2823913c20b3c1d58845116e139c82e403f9f9a15cc78f4019a082002c03380652a6e0124025894a800b020c4e88005018a006401f83c300d20f8446e8ae7009a01244e489b31372260c4ae85af0d3a1c5c35995d12f16266415780bb06e2268458889c080d323740078ae700d6272201fc0c515ce00fc00788dd00d201ae3c189b31372260c4ae871705a60a544e082570e8a352c3ba8993133217e467c40698032031401f88dd001e2b9c5148a3112f2263414a8a3504ae1d146a5877513c627e42fc8704807f237499f8019001632bc0248ffd0b42354a00fc5a11b85006692a806900ce59241cc800b009a012c90596ef0dd61bcc1b48019003e168485e401980ce01ac2ce8018803f2b9c98680c500d6019403480672c92499400f84131dde006c0878e3b2dde0b2431c95a90b1601a4033806b00ca3dc41cc804f009a00fc024804b1c96115c2728db1136a26cc1a58f50818b12cc005408393a2020c4e4800b00ca01ac25e86ab15ce1e3403492652f3e12acb9383f90c7623acabc91b50d89020e024800b00ce0194025806900d6020c579874f097a334c1f881af0479020e57380831426013c02589eb13ae106c767811711ba25a2041cae70016046409d910d0aea40ec29884a10e8a013c814903b086e01347d089f30bba177c1d785af12221e0c024808300ca00fc03584bd13a64bdc35a91cf0922000c4f8851f018a084415b86812d1a094c47b413b8f260124033804b15e6244c09d411989ea046209ac12d026904eea15894a8233149c2ba910d2075002e00581f91372274416a89c906c21a4408c89a10ae62efc4c941198092020c027804b2d6a264c08c813b02d60654781848f1e010d86032804d003e0124034806b082612245649609016a0b2415342d58092020c0279649261a499449f8eef123a26b40e58f831f0a123c4c941f993260b5400281f885ab013c0248af684af013c025857b2afd00161f88005101a2fc2005c00b132504ee0248083009e012c09d400b8016013c024804b010600740cd813baf563b3a00ed005091e400a00ccb070a95002e4c9800b003a0064024804f15ee1ed489381f8803328e44f4979f00310076005806700ca007409d89e90232037c0d7413b803a04ec4c941f98092020c0338065009e012c034806b023206bc2bc8f711e06123c76781951e0104ee35589392b32013c028813b0f9a260a09dc79300ce01941cd89b3135a046438a81af11ba3a542bc895d123a338c4d082d30e82154a00ec00b13a20074034806b15ce3d0c4c98067009e012457b85792296046200ec06900d62b9c7a18067003a1e548a5899302330124027926f0106012c839818f091e3b3a00ec9931332118457385f9003a23746ef8966803b01240418067009e01340258069065e0e5c290866b083626ca005c2d50016264c00cc689109e4994035801f0826006c033810f0092020c0278019091e3c4480b84e72051006600e801f00d6104c777901900323e1200ec0490106019c027806900d611dc3548917072a152c2908257205d006602790230092020c026806900d618ec81b841706c1002e16a804901060f8c026804b00d201ac4c99133120a240c480917d114a002c08c8019003a289409d848f1daa3e7419d897908ee18ec2068a288277013c026804b0cd61ecc4bc84771451007639887c9116e012404183e3009e0134025806900d600740fc85f90c763bb423b86a9122e095c24784411f3619ac109890d0275095e027804d0096408c76a8f9d09ee258a0fcc7c9009e01340258f210be626bc50f8cab11620f0c09d8ed51f3a0cec4b895cf07da144209dc0490106013c026803f0096031c2478ecf1f3619ac09681f8803b1c348be87850092020c027804d00d201ac2ec863b081a04ec20b9023091a3a5475e804f009a0074034883903d22944b2c8257121d105e24785dd1f3904ee09d937e881b17f43d9813b891e40da08cc3e32266240c45286a71382013c026873102321c346ae85f90be63dea08cc04f009a289438792510bf217cc514400b9392513c4d982d50016270200cc2d51381002e34383e32266240c452890522fa0b54386800b0d4e35742fc8536801748c41b783e3082e1ce4343944f0b720124041804b0a6e17e467e937f1dda239424784190a4a04ec69d8ed500320cec0e88f852a66406400588550819002e3fa8815001604620e8c1d1277a302229bc04f009a1b445f78e83188914867ec848f1fad0b563d480df05a9147e02792a9205227c48e08a1e8a2345744934503aede1cc468243058922579200cc04f009a006400f804b2b4e26644ae89431c521c1c18244ad8d225ad2250c2850a4e27d223bc04f009a1aa4ac94457809e01240258a1683ef0d3ca33925703ee0fd2217c6a12f8110ae265878f0e923462212c18317ca061a1fcc7b90dd6482a1dec00f190e1c221bec023190e2ef46c942458d3219dc1228f5e86b72a44568837316e906ee38f969a81ef0d6c0dd89ff273e0f0c5e8838901ed06ee1ad939f0786162c1be89c903750e7e3558bce86b70d6c8d68bd1273d0d6e1ad83c7273e0e7c6008b22873f4e7c1ad83c708d22c5c3538caf07861ad433e81bb22e6))) (q (ReplayFast.packedGroup 6 0x134e2cf8ec6851b134c07880f3051a0a2c5a744d38b1a101cb83448f81a210d4b0093b5091e37fa117c047086e0d2a115c22f0b9655ca044c22b01110a3e9e08029051d118e2d0861088171d1c3a9854a8813151c3a4854e867329ac0c34225844a0222140cb9307d20fac58e936115a90726b65868b0b29063e34f86a116d102ce15d823f0d32464413d80b303be019a0bdcbc118ce0fd20adc8f7120a1b1c8a441579ade358c0c78d7482ab134c01641038c16072c2df40a387d200ea038c1550146056c259868b0b72055c038847f2c120ce4233868b015612cc06f920b221e1ff465c86f10de605e40bd81730466511c2d59607298213acb158143020600b2038c157013e05540ad868b080e01c488796e707862a8452d8959165101c68c3807082af028c0ad85b9158d0556986805d17622da48d98a66820f02d4bd290df020d01c65508bb100e2296a083c2bf047e5d7a051c15b0b82130c2dc8e5d0ab60a042318aa913ce27945ec815902ae05543408b3700ba298c1e592f30396248403888f711ea23bc2058409103e20b489a85550cae3cf483582630146087c3ef87810f8a041c0e444638502056c2e0846323310a060ad979f261a17042ad81530aa216140ac8a5b0c1a0a043f5460d8b72551496881ef20723e2414281cb153917062b9856f176e5e7c60c455b8aa216140ad85b90b821834986979f0ab63a340f696791f1118369908463912223e44028463236601746ab8bb08b8315442c28f0688d71f5c46f8b3e88c72ec45338b68867f1e1c19f415b88c6056c235855bada227f2235c4631a42056e0ad8b2888c7056c594805d06732da45508bb10d023354263429fa6c2556c0a983c310a1056e5508bab059e118c0ad925514b62ebc1e282391d8a5cdc450415b873616e472e8cb314b60b3c26185ad0f0e056c84187d7287a2ec416785731242308414f85f90bf60ce44bd93db1455056e11c81cb0cf60b3c450881b10563a7c2e0934304c60c0451b860d0c1e041c0ad4463a61a0e6c231867b15422ec4232c5731935118e60f86810ae62d5a14fc67b0f3e23d441688f7103e22dc16781cb04722484610829f1d8a098c180860d0c1e202a17eca7b0e5209249b086ad07da11ac0ae97530059099623184650f85056e11c83c5059e072c34184c30e3a1e043ef815b0ab6099440e881b105a179484182fd287a1d6c405c3390efd156e2ad80a282b708e41e282cf03961a0c38e89e1105e056c051455b878a021c232855a900f15bc46847eb830243ac3f5480592ea2b0a3fec6890d91156e2618239059e27841d58845108e22dc448905d09ce156a3fad32b07d2214a3f9c4cb2eaa00123f5d62d123d18e6b9a8af10301185631c807d0c291f76344829118661b3a208c417160a5ad420880b100cd1f6e7868b208f9b15cca0747c787d22c923e0cac116522da45d28aa1175e2de43c482cf0a521ece26085af0e7e3ae2120c2412c311e8e1a68cfe8f2758940c1474187d207d2387c3e922091bbe15796d286ab0b6c007951118ca0d5419346ed8702077c67f46e78eae319a362c8b3021d014e02887470c42003c02987770a0e383c843838d10c11afeb8d86e707d24bb20f1c62f03c6560a0dfc68d125e18cc31081be8d771ab416e800f2ab609243c8868d10fa0afc08a95b9254a04849da8709209e0a9a27bca5f287222f202dc4f700b51aa60348986877b15145a14005800a0ef21bec00506f909160028244836300140d8405b800a016a02ec00500b919ae0028cb080db0014036464f800a1e8a31cc0051dd50276002809c8c6300147b3452f800a14ba30cc0051c5918560028c248beb00145de4357800a0d5a2f9c00518190b1600282c489d7001427545df800a280a15dc0050575177600291188ba3001483640e7800a039a2d8c00512691656002889c8b270014614458d800a27322b3c0051259154e00286148a6f00145594521800a2f4a28fc005161d146e0028a008a23001459d44f7800a1fca272c00519b512f60028c82897300149c044a1800a3362248c00519a112360028cc688ef0014660424f800a093a230c00519790c6e002831a88af001465b441b800a32a2184c005061110660028c96882f0014647440d800a27721edc0050acd0ebe00284b8872f0014ab742ab800a0aaa1cac00519110dc60028c8686c3001463f42d5800a16c2141c00505050af60028c7684af001462c4253800a31b211ec00517bd07e60028c608277001462b4121800a315208cc00518a503160028c50815b00146264089800a311a041c00511b502060028c4280d700146204069800a30ea016c0050059019e002808080cb0b74b65404d941e2eda025d46507b501260cd8e86803f1aac33b401b8cf6174200cc8970b29002e3409372800b002c024804b000a006400d8999003e0132027c6a72ed50136024800b00320014027804b0a36168c090401b8032001400580490096007c02580050092048400c800b0b46013c025903d14fa40aa00cc0050016019c024804b2856370a002c04d13ee269400c8067003615d42b789c9134259240b2893f021e260c00283c3078a02240c34005809a269400c856f134205944c1800507d215d44e49649127e0b3c0a980ad074e26e48bf979f12124d744e0404d809a272400c8153000a002c2b989a10966) (q (ReplayFast.packedGroup 6 0x8475d800d1cbe04a47e48135051e01046ff4087829a003417a404780423aec0068e5f025200c402180830ee6000c7ff80d30886301a01ac035001a455c0c04035a2ae0096ac080210805003600680251fea03940a295371ff9009601a849d004a00347fe859f02ea33dc2444035811e3fdc2208d8d019a027c77c952700423aec021802f025e1f7c3c08ef900423aec0ca8dff00423aec77c8035032e3faa01ac291053a011c0014025804a3fbc01a8ff709c23fea01ac0350a7201e4530800c806b00340b48ef9004a3fbc01a84f500423aec0218d1302ea36347fe859f12ca02340608fc901de549c0968f7f0fbe1e04044821d000500960068087004a00a62cf8ffc804b344c006808708a23fec0b48145051225ac20482ff1ffa05d4280802500520fecafd856b001e31c462e858d04f217fc534402582ea1144b0286e30e463c8cac68c15072e00940024087810e3ff204fc1690019021e00681691df2023c6c6802f00423aec7fb812f008606540cb8dff1fd6027c05b85a1010e3fd414887df019a0a7400180470f0102de06b800c813f344c218844108c63fd2043c0870b4254a47fa408f82ea0032046c43d08663fdc2838ff0801b008475d8f35026600347fb80211d763cd4095804301e63fec2c7816f1b1a00bc064819108063facac082911fea000c220834b1f924fd47bf85ff20a5003679a80211d7604cc0468fef08a23ff4006859d1fea3cd408e814900423aec09580431a2605bc07988b91b1a109401782ef013e25bc2a58fc9026a1d6463580b71c62102ca1b8fff213a110c7ca87d1107a023a05bc4510292152c00780211d76344c62e8c7127763dfc7f88435021d027e7fe80f3004214242bb8bc12f5e100a046cf3500423aec0f38ffd001a16747fa843b006a3cd408e858b00423aec09580431a2636340c1842501e6003c0c884031fd60a44001834b1f920c1c04693f51ffe17fc10f8d48801b00345db81491ffa008475d8f350256010c68980b71fea034406786f10df214042a38cf70862112c22c8fef1fe23ffc3bb803507ee027c7bf821b24d257aa067c00d176e344c0678fc915061db418c40cf9e6a02dc7fa800d176e05240108ebb0256010c06784090ed601e4228844b1ffe3fbc7f88221006a123c20192270305033e05b8ff5001a2edc0a480211d763cd409580431a26033c2a38cf7089611647f78ff11ffe317401a8221001e123c21240cf9e6a02dc7fa80d1001a2edc0a48ffd00423aec09580431a26141c29e81891fe23be421a816f1b1a1094017800f1b4e31742248fac816f00345db80b702923ff40108ebb1e6a04ac68984550a8e102428082131f9204f40a482ef001e31c42a98003185a033c412400d82923ff479a8d131ff616447fa84550a8e10242a78501001a084e5418318801b052479a8ffb0b223fd422a84090a9e084c6c68183084a560400785530019084e0108ebb1e6a079e0b78132827b57ec079813383123be207dc6310e923b742918c15099a0df409d409f95064fd2010c0211ff9011e1088f948043027c0108fc901f63be409e859f0a1630fca7a8e5f026654d47f8804729f63fd410981e7145a3632109cfc90426087411081351f2a3eb47ff828d1fdd079e1bd8f571fdd04f67fb809f027e53ac68980f12a22079c5354021813e344c4ce86f3027a00847f5413d92e64e241a78fd12a8a15ec1964021804237fc07d81991df103ee04f94fd02d208ba078c13d1cbd008604f95591a262674375813f29d64ed4a8e818500420c6204fcf3501e203ec04f8ff681f7097ca7e818081e303ec7f880f10432423ca889706843303ec7f8844b01e24f34a7a40fb9e6a344c0238219028653f477c825f1cbe00c412a8fc903160634a7a89b129d637fc7f5802701f60cbc1af87090522000c1a585330872478c5e18ffe84ab0864a7e8ef91e6a03c412a425f81e2544210cc0f12a223fdc21b8f35008e03c408e82190fd23be412ac18d27123faa10cce5f00623cd47fb81392e0e46f409acfc9043204d47bf40f181e2142c117ce5f1fee04f62718ffa823b0324061833b1b1903c609e80f10a26344c08e81e78dce43aa04fc58f1ff500366ff83211e6a3f240018d111a26343404f81931fd6062c2018ffd1df203e4a7a8ff708f63e5441182510bfe1554197835f001a3fc4aa6851500f6079c03e842683cf00ac20089ef03cd0036411825f04aa00bc10e8137019e10dc117892324721f9c873852b001a20cc24983048aab03e4a7a8ff7005e0c8410e8f35026e033c8c68f6d00fa01d47f88437045e48e42c58de123f911ee07c94f51fee3cd400181931fd600bc10e80cf06ba3db47f88a5d12b50cee9da8dfe851f0cec112c29d1f2904d67e48d13042608741108f951f5a0a3c7ff40ef825a010c10c8033038e167c0b481751df2363407780c1026a1f3c7ca8bf7044a11ea060cd13019a03047fa86111bfd0ed60948043038e020c001816b042e36342ff80cb1a91043e019845109a63cd42aa8d1300860ed40a4854b0eb2062477c80f312de043c7e482ef043242b2224cdc708050ed672f845109a63cd40958043038e1554689836b029e54b42a58fff08921db43b889372b1a1c243f78191031226247f58ef905de36dc1da8e7686d7397c0e38fc923c60dac453455581a203247fa84791b19) (ReplayFast.packedGroup 6 0x443c34a945b08d22a7455787a10e6a14a40b98ac7090e288455f4343a4324c345948a5b24aa1a54a2d8469059e08e41e28baf16f21e84260873502a617941a144498dc244d42ae43b7876e0e5a102d73128a6081464f42f194a20bc451d444187ae2c9221ed3db16fd10e60fa976f0f8d10ce5d790f716f110c6452882d2b4e57f407444279a062b5a0fbc74b03ee181c4718c72884b08d4a98401f9972198c344801e88231cfc60241db83b634dc37993fc88170c144578679049600b2204c71f24b90e4e11c845f0f0a50f41c9917f120219621d6c3e902b20eb2201d471114636721fdc19707550ee637c9240876f1c1c17280ff08ed0ed618e907b14c90ece0f888ac86a74db4761425784ae0d4a1d7c79b0f3a1b6436d864911f60eaa1cbc7570a310e2e5ad8c1116d50e0e6088b1686fb351c93b4013ac5a004a025c67d00950dee54c9113153501262da8df1009237421b5c3d302d20d8e16e86f486af14143734093801e024a1aac00f06061c22037c06f0a890b46a2391f90d950a8e7628d2711410a260798318848b01641aa422f932e24148b442239ee63e1c3ae8f8e83f3199cade40418e9a1e341f9904b04124f6caf183630082591c457954c83a70f040b983b8838b4a6405a8f7682430c9411a8cc281f701fc03b8d6d00cb019c29b900a80af017c618802b80ca00ac08685df00be3a0c53d402b838a017c16e800f0f2200ac02b8899192a2eda02bc02b0a8a0712015d31b02c20b740e28791001e017c2d4889900ca4c6c07981210056015c0fc84d480af071416e8791001e017c2d488992636092486b805701f5048616e824921ae1e44007889901e600b40e9846d0242015c2c441d385ba017c3c8800f113200a40a490f9045d071602f806d8b56088a032c06505ba4accaea805f00da07142d581d3044729d45db41d38e920b0c08f41c585ba0c9c0368791001e0a4444c8fd107f904ee3848aa30eda54c2036c2dd064e01b40a7805f048a13aa036c2dd064e017c2d585831fa20a441fe405f82765b6402f806d051212cc072942b213e074a0dccc8116ed04ee02f96d901f70af42c4405fadb2017c16e82490d760efa02fc35701f60b7409d81b900be0c946618fbf046a5d6202fc13b03720b7412483bf06ae560435682dd077e03ec036800f08e235ec153833f02ca017a09dc2dd04920efc1ab80fb00da003c3c886e705a2071402f81d70275017e1d7942b00be2eda0e2c7910dce0b741df90d70f46071409dc161027506e63c88249143a0b741df80fb0d5a19dcac082a3044606e4661435784920b741df807b01f61e44aad8cc3037204343568327029656041538a1d08e6061a0dcd55b05ba0efc86b828b037242749cd86bb03d103ee07d8227871a074e0868bfc81f717cc319806d07161df2036c2dd01f60c9c195814f00da08b40e98227245e1dcc5f089512761089e16e80fb064e053c195822d0a4103ee0a480fb044e14821a5c2352015089e16e822302920d2c3568249054e56049594223844e088c192434b867e164a07dc79105ba04c400795d5029211541a5924d02c20d5c59c850d096e03ea1abc45501be151a1a5c455076e12cc0a4854f0836151a19fc23117ad0cee1c0838300cd0ce628f86d085f3171c17c433790ce129a179c7351a7a0bca19ac6a1067d0cc634a846912625ae40b987a0865b23d4481929086131ad471e430585ca5d7217dc69909350a8e32d8d6484ff4ed41514141847e09fc32f814085ef2fd47b782fb1f890a3e3a3909c851b39bc17b8fde8513169c1ab425f8b7a2dcc5b18b8110ca2e7a12bc0a506710956191832b05b654c2122c68b08a2116474d422fac1212e200fc78d003d08a61148e708023057c0b29779002108a6271917a844b1e1439e8aed2121007600e8e048437034c0658d9484330d5465a41c98d560722109d17123164c92108c2390792056484a83310756224436d88f91515079e0ac93670313425447791350661051e685890120c2194444886be827b05a42b5413587c24e7c006413395a6045c5b5412f81ca455c073412d89820472095c00f1546377208fc00f0c2904763c48e98821f1e3c3f941078d221042078d6dd020d03be1f48d2281d31c4c49440d78dfe091206ac4530b85033e1118da481930c2402e40c19d165ada05bc1471c4d027e3c3863e811f2f04624408d9c0e189c7404089866a39ea043c2951519011e2c682570b4901063758ccc805305249c9402588b208a2006c0211fee00340784021806a00a479a811d0b16008475d800d1cbe04a40188043080606240c88ef91fd600941488ff5000601040238da70f021f547e4886b0fde262417788290b763ffa023c0291e6a008475d81891df200947fa8ffd086a10ec7f8811f1fdd01061088224805300a401ac021001a00d4201804101aa061a020c0211d763cd42018189244e3be201acffd006a02fcb674035801a397c7fd84e71fde114476384f5029a153c01a8ff500423aec0748129006254d47f884350082220c49287fb008e04d2020c0351fea54d47f88435001a397c7fd84e71fde11447638501029a10242a780211d76021c0b58d8d00823dfc1da836a808310d422880211d76003472f81290062010c044800300823fac19b83b31f921dcc7ff4041865e344c02087730ee208b418b91d68083))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6408180410e6a34b409187130ec6239c45d88df10ee23a447090610476486400b84c10a92421420a825f261a1c4c00f8a470f120b3c6a2846a84bf010408187130cfe088c58b92630fb620ca11dc8770e6a1d641778d1f010e4c342a48a4d0446340c58d4223859e0f1411c83fb2879048e177875902460d6c26087350a564c341b98a410082040c00b82231e3e4864b5f8ac50f120b3c20f83c50472181456c8ad70d5e1d349449101108617e41d283ab2d86065c63c42238e6a14ac986837314821d642b7887f1a1e22a47a98ec5084d048e46e81028083040c389875905de007c091822317024c3490c828513162c8c3c482cf2aae2dcc5b187b3173e2fa402042238eb20bbc111823b24ca021a11dc1030eb2007cb95854502061aac34482ef261a486493282d10476291c26c8b1e84771a24355930d05de0b4414a823b11ba2b5a11dc29509b223745204223803e0a12091c01f050a048c2b781030d561e2c1fc84ab0fba1d6400f903b25a2269c4a54123a61a040c3ac82ef003e29542b78d0f16460f5c09182230dca0fbcaf8949921d6269c17b8e6a84470bbc3ac856f261a29546878b2302462b6c4be82cd0e6e33c46fd8b6282475b441c840418082411a081c1232432040c1778b871a0611ea091d30d0206296c59483c5059e08e47488b870246040c52d8b29078a0b3c3c482390e26054c0b1815f07562114421823b174a088c25f93348477007c59482cf14b608e41e283ab108622944168845116e0a1411d9265173a186c4f084db20ba1d6c26f85e484770dd43aa875907c64f6c10486b10bf21d9c219836f060a0c3a111c8a5116e0b3c3c483750f162e9439981bb2c6246145bc8b9d0bf21c9c915851121c21012091c1031652048c83783e306ea1d6417784cb06da08243e04123803e0a143ac906f097e132c5bc85450e6a0b3c3898a5b287a210c3c4979082071c4c398822306e65bbc98681230786040c167888507d24234526935d0dd2240425f90612d020e9a081c2232dde4c34523810306e61cc48c292650bf22b1458f85fd0475048e8498759024622141f48fa514a2341c2fe85f927b6294a091c731158a291c58f81230bfa17e411dd3db1641088e98696ef0446237c828935d07d2040c52342238e62007c59f410391ce237c45b905126824d748b48ac51642040c9ed977d26ad040e3ac935d22d210e41f48b212d4e4d2a043c0872dde2c6a043c01f010e2dec5be81030446237478f422396fa0f141678aa7144e0abc2fc97c908fa2e02081cb83073623645c387310206048e8a79342820717e42fe843c810f4c34526401f8206237492a801f04765bbc4c5401f8966021c00f810324aa49943c5868912621e54355972709561ff4375823302460a2c1ff8cba824718eca6084530b5605e42444087803e08ec08192552c924c348b0863711ba574456d897d02464814758401f8476040c92a92652c924c34ad4801f00062e9c905910f2dde1bac12f91b909122a1403f94cb08a6111c2d581ef12ee088ca2c808702ee096c53b8f9284bf2e9c0bc81730b5216ac2bd90e5276a4d14254825f0662370a043c0870c9908ee1be823b02ee443a11dc23b06fa16840d6920b0dd60e4c08186b5261a1e2c20982c90d6625b403f82870452304c8dc4413872608a40819255000649941c9837d0476168435a8947082637248a284e30ba9104e229957686fb040c1c985ab06fa592487592652b521a54b7780ab082605fc07c8166882711e4114437d8726040c2d5823b24aa1ad493295a9221e5bbc257848f02e242a46a3837d082655dc2de90432042139c73a448f872616ac932869501561f8c6e1423b82064a6c92a86b524ca2adc11d43938206574400b435da1f216aa198c6af23120d742f842f1976a2cac14a8ae285471d143a88afa8207040c93283930b560a8c4988179158d0a8e98682f124aa59241989265221e5bbc1e1908d08822a245238b1f05462c8a1c9c39302062a14058910f02e6499434a80ab0b520cc42a88589017a1c821c9c103221e05e454242f1ac920cc4932847a82075bbc98696490662499423d82f1020612cc591410385e2482c385849d24aa5924932869f163e2c945448103148d0bc6178926524aa0e4cb24833109861a7cb8d908d0fea10e44fd97c3152d0bc617884b316c50e4e52482f1a4aa5924932839314ae0bc42598a5487270e4c247964924ca2a5a247d2552c920e4c54e873104721a9c198845f0f0e16b434188c1120a303a1c9c33124aa49941f483c50d4e50f41c9917f0d062424881873117310e4e3538392845308a47388beb203511ee0388b9c88ef1ab465d4331866249545c1930d08ee499423d83e32c922a4c5c38b7d149a0a8c5c086892dce2c6c30d86ad223d11ee68a9255261a11dc1989265170e2e0c58d83e92c9229345be8a932ece186c8778b810bf247e4368447788ee12cc24e833124ca2e1c58d83e924aa2aea23bc4b3093a0cc49328d2107ae41e41f18abb170d11c634f88c70d710d0e2d485a519723a0c0a6804686630d0c1989219261a1a5423487a102a6443ca2d92552c9249940b984872d6a101c24e83c308e211dc52a8b2316c62dcc9a588d688ef335c48a44718d2a1e145448ced153a2a5c5528a3b047219ec27b44638bf633e21a1d265173a5924932834324aa) (ReplayFast.packedGroup 6 0x67c09a8d3d023904d61e393a311ea23bc89a8783059e06ec38f84f5161606dc57a8b150d5e074c09a86470d021a144038ad714820b5457e4135a74623e43e5857511ea21cc1a3840711de44d409a94b7107e2bf411c95c51481074e1e393a311ea21cc38f8575068e101c4779083226a0b3c1d290890cae290440395c515f904d62ba8134836f0f1c9d188f50aea149c167878309821c7c69e88d4833f44ac2ba83c7274623d4260878309ea162c2a2852705e504d60c6936281172ffc0078691020e539c04541278306061c2408288818f5604aac85aa80431ab428f84eb0d950076356868b1df612cca2697a708fe5a9416084bd0ce2119c010801d05fa123406341098032067c5d840c78056003c44c85ab02ea08a2015c01902690076356944d0d1612cc010879515925e9c18f80df003a16540e983e3005627f41c8804f1faa3f8c27384e11caa3f740a4853909d5013e00c8fcd1e3e013c031402b87a64934015816f06c50076356944d05861a2c259847f004247c43ca846728f217e456496a501be162c35a87d307ea27f4afa81f127de4014801801d2002381447283f7018e1072010c019063e1a2c259847f024e119c356944d05825a94bd380df1df6042401085ab02f205d496788ff0bba4e7cb8340218d5a5134161868b096611fc08491f1063e049c16084bd15925a94a3c97a701be3bec14181b70f6a0fc496c80208427006460d8b0d1641008600c847f0ce22b24109800f07c20082109cc371b8506de3568cd3231257d437585e70bae5302084c31f0d5a042209bc0191db500869cf8020824f1ab4a2682c1204e12f2084d44d0582162425e410380322dda076c2db0676263a068c2031b05027e1fa827c80e301c404f8d7f04b235da04fc26104ba3d92038cf751f52096c6c44041a082049c81a401f942a545200dc749002a047a00cd2552c92098cb24801b003e2edc0208019013e4994038409f803e2edc00d86952c920104142809f2d4a2a3c24e8888813f007c5db801b2c92010400c809f0e5e0a140688a8f20fa084a068c01f176e15bc8a3903b0a8a540428580bd25a2252a04fc0d111c24484b64809e81a3027c8c285f9003e0a1402096490ade130c83e96c91112223424e825f1a5e084a04fc0412c922a3a00cc711050a15bc2618b4117761cc404f8ea10bda006409b887111be034408184f109da461421d80ed021208843f789410fa9006eb2481b700362a4a131c01b153901c60388ab484bf01c4798421380362a6a0f7c3030bc506de887801b2c924864544930d147608e4234869503de0f0c0db83a902a61e820dbc01b24aa592454e801f03de11a49868a3b152a486454483c304be084caab8a910e6a14ac34a884310f6229490592650e1615148958a97036e1d8c19792fd0c261e840b897431cd9097e3d4935d100624040a990610fed07be15c825f051a07ba12fc3e30ba60f8c255826307ba4c3412f801f0afa0ae400d8a8f15122a545488ced153a0f944a28a87152e1a3c3938e7d06f50ae61eb8263ac92098a146c25f003e161c02c87d283df006c0f7426384be424c1f1801f00362a3c54b8a95243207bc2be95b505fe2a4454d89451539097e64283d704c6097c1f187d30d665bca13bc1650fa5098e1eb866904be0f8c3df87d284bf411c1eb801b07ba07ba11dd08116f107be0f7821380362a82107c2b906fd07ee260871b023907be1f48a8883db329c5c341cb8ede2c0a0d3c74b0f1e003c02c86072841006e92a801a80f711ec5c3401b808207b40e5930d0082295c00f8b8f0036343c5c1401b8e3a16b402081cb003607bc03d801f171e15f40d38b7483970104b778b248037010456e801b2da22c9200dd265003e01040f7930d14ae2e3c5cc8683003617e49a1861b10b20f8c46584ab174e20cc5b2401ba61a010452b8b9903961a0c11c83c5059e007c56e81ef137e2e3c0fd93430c3609dc2228a27115621641f1821d1042232c2558263174e1dfc9ed84a500362e820fdd30d0082295c5cc81ef15ba26fc0fd943d07c612ac9ed85bc83f7072c341871d04720f141678845108622dc40f882d20ba41ac13184db060210fc10e877e83df01040f7820f24ca2e640208add17422ebc9868a5703f60fa4b3f861a83f7007c020807b03f62c92107c01f00822ebc9868a57171e0fac466890120c24cac5929219170615bc10741ef8082007c5d7807b261a295c0f781fba43216120f7cb250f8e2f24995407b803e010403d9545261a295c1779265173207bca42407b80f6230c00f8041171e151450741eda4ca2e62091cd2d207101ee986804114ae0bbc5c1812303f6084c592823b0e4e2e640e58ff91f1207b40f79483280201ecb1c828c847701045c1812303f61e92109c1fb00824c3452b83c51ff107ee020930d14ae0f0c22082cf0472084c22f8b648247007c020856f171d040e142856f14dd01063ac801f00822eda043c1f3076e5452020c6950f4e040c0208123047615f43ac82ef003e3c749058727010e0a140fd423b8246040caab823b00825bbc3ac8b2d20fa0cf211dd0470205048e0918041020608ec12f8b6b20fa2d6a12fd30d14961d6469682ef24322c641a082cf078a1d4451e8b6f04be22942108767222e17e4357910084bf08e41e282cf1086226ca1e83ab031a166c24f8b5a8477)) (q (ReplayFast.packedGroup 6 0xdf66b095811abd0d4e1168e02863319d4bca42f18e861f62125c3b928910016123824b00090bb6392859d0b3e3d3a168cdd91b663712164c3d300190b1eb6f93a285570dac98e407180e24a9a02fc68b00be089c3c88c6b070a48bc5e682c72802106c15591dd08fd0b1e3c88c6b02c205bc2ef83c5037a5a62057c2c7015d0aee37b927a848b1e3c5ff82448553194c20389c481af133c03480d685470d645494293940a37e2146c17502f23772134c50f1ea9094e9b08ad08427130439d840883f716b40fd41b78dae4ba203ec07d00ea14fc32741b589ea045c6f240fb929a24041e384dd22ee416a074c4c30d99031e12992bc8113022446e896d0d661e34074944d0d160362044c96d01121cbc46e921f0af21accad9918917aa03a407d8017018e06dc0da837d042609a416495e705a109a60ac8eff1e0a0f94294828c836f0c0c0db87650e2e2b94260826905262bf45fd82d306a50a4eaf38af884d32c84af38b48836f19f40db826918222cca134cb210cfa180c9558c1105e106de0ac85731e1103ee5d38adb06f20a8c14a8b211662491c59e40e997aa03a48968a7901ea06dc37d874502da05a437a803f072203ea0dbc579036d06c67ac97b9201905ee176822882ef449c0a2c3f1011103d633682f8819b0dac977408981ea0224066874d0e8a1d3c359824922a215e40a282a5055207c4ac09227018e01dc00b8ccf173e2d8c4568b80828b1d3c3a8912d0df65b2c914816d184d03ee7e78df703363ac207ac6fb26bd03a617c9371169d02261f8874d01122e2c3a88ad50e8a2e3c074870d0df61bac9a88a4f01ea0f0c1e987991eb62a5447a90d3114a2e24b3484310d0e2e3207ac6fb2d9503a6114808981121d4407d80e9019a1d1407a875114821bec0a283c32d9505163a8874d0e8a1d3c39786eb001a0f4c56e82e515b22a1c83288f711ea22dc45296311dda2b5c2fc860315b6551cbb0909d220e445207dc0e901121bec9a887b5207a03343a8874501eb14ac56e408182ca0202074c7450e9e151202bc3d300ad022604487450e9e15d42a285e081131d443a786fb011244b49af408981ea03a43da80cd0ea21d343a286fb01124274615839d022e3ac207ac7510e8a1becb6b839081d303343a2874f01d214ac0e940e98a8a40f2066c7510e9a1d143a7872f0df61bac0668ad116e22dd438680f514965b2c1e1879911ea20b445283d306b62a4486996690ec203a45b78ebf16e503d637d83f126a103363a78102819322ec0d88b20811f5a94248407185260322014c7230c4e2552012c025035a421a012c1752d9e00a40568541028a05dc01286f10dfe1c1c37c86c50bea03ec7294025ad9e54440bb8029015a15042cf8145019a1bcc38086fb01ea159c62e86c5063200943178269011e31ac0bd8bc11c8a1f4c0388e8914810336b67802902d205dc0a2859f0b46162c15d90351b36355478580cd116a549c82287e508863cba15dc59f0b4602b42a083f7067e0aec959802a87ef38bc6aa88b4805305d4b6785a300510eee17183ba805300a424443efa0260b921f0c2bd01ed0f762b8821087af11640a7806686ab08a42938cf2862329ec1fa415586c65c1a002c78f02aa0012093c78f2d5e049c18883550ac205fa1e2c489083234ca1dbc55f0a3506e63c19302803300640dc403f803200fa1bcc01906f10e9600c91b281ef006407b435980320d621cec0191f990e4e00c8a1a86ff0064300437d80322bfa1bdc01913950dd600c870286c700641ce41b5803206d20d2c01903490d1e00c939e866300644ff431f803238da187c0191cad073600c81cc860700648f743018032469217fc01917350bde00c89c285e7006452c42eb8032271a172c01915bd0b4600c8b34859300645ac42b980322e8a146c01916250a2600c8b26850700645b3427d80322ec2131c0191751098600c83e084bf006454f425b803229fa12cc0190e59093606591c483030b941ed40818102093429783c108da11bc175802c829706040a582f4845300645c8422180322e120f6c0192279074e00c8bac826b02d4015411da256130438f81350e6a067c08e41bb8caa3a920cfc2cf0f06240c48088d50f922aaa08ec19f13fa04d489583c7023a2edc39a8295033e06ec0e984c11d4a192caa841d38c821a1433e8a410f565af442441bb833e04d439a912b059e0f1c3c184c10e3e06ec321864511aa23d43cd857303d906ee0cf81350e6a44ac16783c70982507475288ef0caa420c1d281ed08ba27f20cfc135052a14a439a811d176e44ac16783c7098213d40dd941d1d4a067c47786551a8a420c2db83a50b3e4b640a983e322a906ee00c912b09ea1c7c260811d176e04d439a8529052a06ec1e382cf0f06190c46a88d311ea23843cd803f2bfd06ee16783c70af2067c32283e3036f1efc3de86692aa5067e94d82cf078e507475288ef0caa16bc6a29083074a005c1f19131161104d608e8bb722560b3c1e384c10e3e04d40cf8579253606dc3a181bb1d4a16bc07541bb8cfa1914a5e8ba6836f130427a8b0b0b5e1cfc752867d25ae2e9a0cfc3c7033e2bf42b9933711de44d48ef8aea833f2e0c3a182cf078e308a09ad12b059e0f1c260871f026a2c5439d8b510dd104d689589db13f9047689583c709821c7c27a858b0a4e15d49d1854511ea) (q (ReplayFast.packedGroup 6 0x85e24f8496842b49ec1724211850641f40e9406182b20182038c07100b9072e3b581ca833f1c640cf420d87d20ed20f3c57103cd051e1f48146836f091c0db41f981ee0a8a0f2c3d3044d0756355944c838b08d41eb4061a12a0ea43248060837b18941fa41b780465d4a0dac0931c8906c606f92d6811f1a440ee808e83230b4c1784141822e0cbc0da8ec10ce603d2089c7830f9206dc46940e5898251aa005c26301ca15d40058b23022606445c0411380162c8c0898b7304c603942ba814117564d2c07d8a9b00b20fd480641418226555c5b9400b96c6044c5b98263282e2e04608868514aa017413180e50aea1c5c95392cd07a20f8c1f88b971916002c5d54113822603942938263175605045c08f8b10f24b74326419182b204a41088bb3153629543408395172d0506089826301ca2eac2ba871702821e6c47a887b25c219320a0c3c304c603942ba8717057a2c8c07b83b9072a57141548b968227039429384c104c615d438b89cf0e761b4c949832d20ea2e0443d849d09f606449888685257e2952072c1131756039439d814104c64a345c04141822605045d582630e2e059415e84570786295434295ab26c22b6a0a0cb2302262eac072873b07d2098c0a08a5514161eba0c9c3d90712069a0a0c11317560fa45c6826301f6050454d40e581ca2dca089cb8d022605dc0c98b47033715e40cbd5a310b611a436e419382262e340448b810af20fcc9128da315b5044e0728b7304c61c5c08984990c9905062068be682774ed416840c5818a1de2094c15908ca0f1c16786490c8e0eac8c5855881cb2e34072945b170103960948a9b01ca2eac13187b1078e0f2c591805d14a904a60728bab02522e34131945b170215cc26187b107864abc5d3853b26625a640e385f9251a5a3439c865c825303945c6826315b6516c5c08a431755044e0bb8b2281cb57445c640d382ca14ba067c6990ed23d2424340cd9fd205b400a8d1681971d245e0841b097e2f6a064c2db0e9631ac1c284bf1d520da205fcf331bfa064c7f44085896616acb038360810734b45db407f956206c203bc35114d501167938e3880874e5c0e94035801e1d2ca10933306ae181a019c739019100c661394fd05f100be78581971dbd0096065904c8013403c70d819b1dbd000601781ad006600042d1814d00120d8411885390a821144012915f04aa09b42444009801200bc0198001029a00d40188541299500d601785a32cba0002018c1ad0ba230d413f8d308013000401996d3005e00d401883f5069e0d340d6859f0b4616341b082910a72114422580251cc6002201ac001005e44ec07183610a82532c37e8c98806700bc2d180330a8200042e8817903c20bea019c001029a00cc1ec915e806700040a68033045a00bc2d181c5000100ce1ec8398806300c401780892ba200943c680010b3e00cc118822d2ae2488c3dc86eb0df61be41958cde806700bc000859f035a174405694cb19321d4420687b8806300bc03b859f244a00bc03f95d1029a152a000c02f000208b401a802f000208b40a683530ba211442cf8932800300bc0008539006206b419d80bf07da00aa018c02f0a72020c29d85a3029a516cb098425072200c401995d105560fd2019c089019a1f4c170900d06f215cc0f24001806600040a68042800300cc0179371029a15040d68c350ba2168c3b980830eb200942cf842909de00049da8275001100062e8820d26e2168c368859f0346000c10d904505da000476f8e2f1796110c0894033808a00cc1a4814d010a43941cc4085805e28cc0d680ce806700cc0428381017f00ac171824908e902160198045004a05341cc825500ef01dc0bc81bc80ef17440174045805e0e1c01ac5410ba100ce017814d0066038c11880ad1f7d00ce01780250b46053401a8f811cc200cc021cc990a9500ce0018217006640140698d1d0ee21db43b98c7b05c240447608443008604a491c4035805e02240a687d326320924a8f827f1a720a92018c6d106721092017d42d219601dc0a6914b0da200c4a9081af2a8a548c05f80e5001e000c190931903f239040228035010a1f4c0f990052022363c7608443043e00bc12e82e102272b6c08982b681cb05340d79521229600c44d4838f0ee20054072824f28a103960a0802a80ef05343b99590806300c403b8035002a421c84f407780ee5b3c04294cc819f06f419d4077829a584c0d74031829a00c40d740099f46386c76f8e73208a0c3481a902b042a04a4004403181ba038c07280790062003c04296130eda1dcc36880cf0f1a093485e807715e204ec13181d50b8904ee85e878d0da204ec6e481d5072504ee1e1852515b62c8c1dc894f04f22e5c18b85ad0e2a12fc280912516e501de018808500f2039406e80772c261db43b980cf049a42f43c6800f07860534153813b060e0bd21dcc3c914a90a9e0a68501004a0bd2126cdab1672134a067c0e501c6584c06e800f0786268c1fa879117824c7416e824902d22bc40b08c0b27ca0a9c06784011f9502161c292d0806300c4b6780e3000500c6157882913460534b67807901ba53341c787710eda0d241a680850f22432c5a686c5006102161e183471c425e2a018c08313460c840018e73208a386c0d7821f006201dc07280dd12e640d46cd8edf0886021412e81290499) (ReplayFast.packedGroup 6 0x1e343da8045225a27bc639826105aa0962022c1c5000601b4ac0811f02e2252c02284e32de9047e00180110afa07142b0811f0412254c65a806d2b02020cb7a42098396066208fc1cb00061d140cc8075801e047c3ba807507c9072e0b281c5854609e418d417d955a35e451f408d8dea0662008c3db0546091c195400385465b942a282f1073e000c143838680070a8cb7285451c1e421cb6783070f1a072c0e2876f071205243a2837905e20a8c3c683f117a20ffc17480030e120ca44f6817c80070bc41cf828711ba2f4414d82790e0e41bc15183070eb20044177808d02e60df4001417d81ee098409d817c83e7198406c80b6800710b429a8003043a083a0e8c00f07560ddc2078004833f108c941402f805e403a0abc143001e067c0f9835f18c902de8fb83fa814f038c1ae4025816a090c1ea805d21ae120c0ab954b05de09441cd800d079a21343f0884b0fda56fc0128291014e556c1b54025801a02dc00180251ace26246b7415780ba0bbc128839b07aa00341e6884d0fc2209cadf816105ba59dc12190d7090618640b4816f2ab62c040538291053a3944001837d0569029e35b80a702ad07263328b68807300e417f419f801e0d5c0f9404b8d3a180c025419981ee0032043c2a90541013607c86f1010e01320cad00f0332386a077cead1dee06546fa403591ba09f434f803500564d840a982ad02ca0ae411087390f56240489096150505032622f8282806b237413e869f006a0ae415680c8806b237413e80ef006a4c641bd403591ba09f439c85d905de0bcc33f82f705d60cbc8948d1d120a240c01a917d117622940e986032c2211c4b39863d20220ac4159843504aa16e40e88f81078a40244dd87110ec103be46e827d07c644a4482917d01de4dfc31e85f91bb6074a077c2f311ba09f417582f707c60fb414480ef044201642ec831e81df16bc34f9129120a5ec445d823912021ce433f822f02b2423407789d9033e0b6416b937f1b6a5efc132843505660cda064c8dd0d62412c10480c90f1e0722064c4150eaa09f414483e9039201640818a650e76240c43d92890192074a0e4c28904fa08840ac93392cce0a0a0cfc5f90c06376c0214191963a26f458c41458d22078c20b411d8cfa10bc46487c924f5044e12192b70c120efa063c38507a6328c67f8bcd2a22023c5a24063aba202241f1803f06de018c00b81770efa21d491285f90e161c8c2bc8303018e088433e8b1b16fa2b4c5b58b4b0b5a130484591250322138494540c7807e0dbc00b88750e1605dc06380cf85ca040c24c8288818f00fc0bb836f002e21d4391870b0cfa031c0678a9109322a22067c2cd025215cc58c8b1f162e1d0c80340c7950e32b42638ace80c7037c01f404f8aa215c4a3b403f80c600fc063804f2aae0d6a063c0cf018d018e78f8063073a44ac0948f5280c7018c067c3f1007d018e01f839d0e2e02240638f5b1e3e018c16392150786072410d40c7807e5be401f835b009e051406387bc809f0e74895811d1ea500fe01f804f13fa3f6c0318a9d073a2b744ed8b25059a1c5c0679751171e24042ba8113097e4af2067ca9d073a516c1ad8af5098248340cf89010f924194592845714ad00fe7ed804f13fa0e7438b80630d4e033c5db945b06b6130490685291206240443d88a50f9213e434b875f082a089c2fc97bd250611a437c8565007e0c4467d90130e55033e4fe8063073a15d476c808187860f82027c9fd073a3c7c7ed928c807f02244fe80630d4e020404489fd019e013c01f8f1f07d62eec56e40cf811227f41ce945b15ea01540638f52810302244fe839d153a44ac398928d01023c7a042c6b5019d002e042800a805300a400543a18742002a188c3110015015e02b800a815f02bc005405f80be002a00ec01d00150bf617e800a879f0f3c00540218042002a00dc01b00150d0e1a1800a873f0e7c00541c98392002a218ca0d001507560ea800a88535ae40054427af4e002a046c08d0015047e08f800a837f06fc005405380a6002a078c0f100151096b5e800a81bf037c005442188ee002a20fc66b00151076652800a88273a5400544099dfa002a202d6b700150306060800a88033a0c00543ff98d2002a1bbc37700150fee65c800a87f35e5c00543f789d6002a1f2c5df00150f5e5e3800a839f073c00543d18d6a48021e2c6b51ae50ee635a949e876b12ec00543ab9a86002a1d4c6b513210e6653d800a820b0414005439197c6002a1c7c62300150e2628f800a80a301440054115822a002a1c3d57900150e06a26800a86f313940054373898a002a1b0c79500150d66a17800a836306c40054353958e002a1a8d7a500150d3eb03800a869b2af4005434988c2002a19cd6d500150cb6b6e800a86572f3c0054321978a002a186d47900150c1eacc800a85f7523400542f9a95a002a17ad1d900150bc6637800a85db23f4005427184e2002a170d19d00150b4630e800a858718ac00542c18c52002a15fc62700150ade310800a85570b0c00542a98d86002a153c6c100150a96356800a85471aac005427f8d1a002a13cc68b001509d6343800a84db0afc0054263896e002a12ec4b30015095635a8634849f0b04005424d8962002a11ac6cf001508c6364800a845b1b44005422795322b641b98ba084370e741ac83c71ea5)))) (q (q (ReplayFast.packedGroup 6 0x241445b945b0442130c0e9871104fa1cc4141837508be5c442ae82ff02a61a4409385f90255049ea2d8221098609f4480912108be15740a98903114a074c3888731024e04ae3b0966705124d8498e803e824f074c30182b90ea6185c13e945b0442117c48188a5120a218c2c587310d3e0bdc175945327b61ac4b98819f082a04dc10085d1092a09242ca849d05260f0414590ae823f09f408f81d321ee237c828920d0505047e0e98529098209f434f86030572047c012803519f60b9208fd3db026d046e4198282822b42640ca40ff88ba2da2027c58b009d03d62c58177009d03be1a382a50aa201ec46e830705e20f8c0308ac515122c7c52382cd1242308413c85f906de16041c383910efa093c31840eb82b215c40c483ae81cf063495d40dd82b20c748c5844c81b7149c08140af87e60222035c3d9047e09fc136827b03be4a94057863100d6082c1fa835080d7003c1c782ed056e17d403540d584f2121205fc78d0d66261a035c77b051e318a009d557093a02fc06d856101d601ac06a80ef0025035624e80bf01b6134437886f90006005c0758bb70eea0354035846902ee05d406e8a4502a9037624e80db09a21bc437c8003002e03ac5db877501aa037422980e681df4afc0358bb70ac21be43788003002e05dc3c787b70c0e0d8c9f486f10df21dd40a5831b0d2234d42448175027501ae5db85610df21bc4001801702ee1e3c07791cd27d2181c3db806b04c23a14093406b88d21a6403540eb81b6000c00b849d01d629d4077c179091212b42458d3281d7000c06d80bf0ac2005c24e817714ea003438380f701d604340ba81af091212b403c8d3281d7052c19340db8006005c24e81770f1e4afc83780ef02da05ac0b484ad01ea03acaa2800d068e254c70392cf0e8a09bc06d40eb893a4afc077906f02da05dc07540f5aa8a070a077c49d0006005c53a8bb70006005c24e80ef257e05dc3c7874504c203c600781ef0e1103be24e92bf0006005c0bb8a7501d70d8c00640db893e387c6bc8a48817f4a8424e86f9291202fc5db83bd02d6036a05fc003002e03ac95f948909a21be437881770eea03540b593b516860d8c0a980bf07c6293c1148ee916390356234848501aa1222075d4890df205cc06dd3e50f71014602882b70e8e10546778774817b0a9413681bd05c1012602480bd085205aca444049817a0f6c011951d004e0124b37816528ea36ea024c0bd0092065c1ed80232a3a571c0d680db1b0203ac1fa93d9040603bca2d95dd03ae0774ad68a1104aa38ba075c0bd00020f6c011951d004e06ac00492c928ea43540c083650a7207f42e840db817a0f6c011951d004e03ac06d800881d702f40cb83db004654741fa93d9040603ac077c0f700560034135816d01e103ae1ed80bd032e0fd49ec85a50356075c20b4049a44a02f41ed80270092036ea2d947480930f6c06d82bd017a03bc07b82df00465474ae380f501d617740ec832502d20774664804881eb036c15e80bd01de03dc1ed80232a3a168c99983f5001103be00680db817a05b4a4440bda8b60f6c01180ef017a036c2d440ef81de0ff2078c3190ad103be1ed80272a2a169a075c0010b49026e14285750b2d024e136823f083a03c435480d706260f3c2e48af105ce046c675408d8cfa127c478408787e61e340d983b91995020e4a986df266501b603688dd02ee2cb2036c1590cfa5cec3e640478cfa3042003c177000e06b4023817503560a8c031c25d0105011e46e800703560a8c0d680470b42107c04481d50522037c1b08fbf26e2104c127806d00c605e41518083883e0d4a031ce0700c60d1c077406d800e011c2d08413035a037c0d581d51f7e0a8c20f800321523a340b68c1d0646018c1a38e491f89011e0ea800703560a8c023830c808b04ac1a34007800e011404482a30f1a01b41c040758b56007c6e1406d82fe0a1c609801c808b001c1b095111b86011404483610f1a0a4404385ab0292073c06f854a808b001c044834d0f6a0d8400182a30f1a01149da8291030608b41fc826101261f8c08595ec808b0d84a888dc3000f001c1b94011878e07e2003c00301120d343da82a30f1a004400390a9276e09e46014007800e109a008c2a30619001e06f8007069a02243da80030f1a05ccb9a863901fe003c9da808902e616741b093d70f6a07542fb836700c617bc2098346800f000c0b781710f26026c20440038546092c02281c502da05a40e582a300060bc446e87bb0df60232001c0450022000c9d081c502da05a40e5856303320a8c3c6832304ce09d46224003808a07140b580031c021012001c045038a00440b6954502d2072c2be806d00061ed4003800d01ee04141938075067a04dc1a08083059603ac3c187170f65001e008800300da01140e2816d02d2072c2b0878d025600aa001c06d008a0714008816b02da15f465f954502d2072c00182f1176e34b407a87511bba340407b8f4b1af23de472c8eb51b162a740be825f0666001a07ac0110afa0bc45db8d2d00da01140e2816d2ab255140b481cb00060a8c924874d00ea03dc01f8fc280eb0744703406d808a07140b5816d022901160e58011038a158c001878d023e01143a2807506420982022c011038a15f400182a300da560402296e301e9011600881c5023e15f42b081cb0546) (q (ReplayFast.packedGroup 6 0x2e2a019c03500322c6c0198b19006e066c0098b1d253a49ea01bc033163200d458d8037158a1f4c5a94037803219f40598b2900662c6401a8b1b03222c5c90689010f921e5c34f873b20b202041e18469048a022c01c8b1f168a5f0c5924033806a2c6c00c867d28b6230c2be8b1d031e2ca42ba82bb112a056c1f180330fa500d601a8037003219f41c14037808e006438b805d009e1a7c2b987b12ed6323401b83c307c6054c1dd83ee808f0064027804707a6016c3a4823d07c6324202dc019009e5c347c6928c809f05dc027805b2e1a27f202dc01902ee013c2b98717008e106c0a981c8809f05dc0278b9300b6296c00c8aa120ca05dc0278b93003219f4477913500e627f49b081532d2501ce47a855100f62a8402d891b16d22e9422f84c3053e06e4570404782ee01cc0238b6880e705dc2a880190cfa01cc1c580ff08be29cc6a840738032117402e801902ee063c5ad8a4b1522117c38c83cb018a01cc0a9873d04a502ce38b8018809f013c07a8018809f011c58b8035809e006407580b3006a006433e80bb16be2a3c044871907c6056493e40bb809e02ea059c019006a013c05980c703d629245af82390b9a0222063c04f01d60062059c03500321544036804f0cfa02bc07580b2815f0f6405740b3898e2d7a057c699016a1d14007878d0736352c20680bf180621d4b1983150309013e00c867d0f9a304447791350032013c22d81590ab1013e00c83c9149202fc01ac39b003219f4027818f015e02cc0238b5f019200441ca8b610f9a031c477845b20a200e401a40c9a11a02ca062c0c50db21b5488d855c818b1cac039844911dd011e0238018816700645b480b3111e477a059c0af073603141d28395173a00640278b931c9e0f0c5b4845f016a063c3c188b7113e08dca4880b3038e12bcb178918818f1e0c47b88ef113e44d41d18558818b2da405dc1eb003102be00c80af16d20e6c08481ea815f006433e908d07923044524408781ce50f201acacf0ffe2c5a00cc0350206021c13e801904525e6c481887b0e7602bc18f9084815f021c13e803502061cec00c82292f36240c43d9085082a047c057830f120a22ec08d8bdc815f1d1c391862d0c3e2ba47a08774803300d408f80190b5a16bc17f82b90d223d8430f8747211e4a0a00cc019044202bc12f808704fa00d4081869f0176084c14440bb82ca4af49b084bf044a0b92057c0190442021c13e803502061cec14196b10512303c481887b120a45f4260878f023e02ec17f9471015e0ae417295ad09a231aa05dc1030d22078c083838d0a8604340a88ea302220c7c27f4019810e00d408f8019017603241e982dd0206132413e873b018e0dfc95981530189031e0f283d30f2208645a28145018d032601a81030992021c13e873b05120dec0ac80c591160a0a05dc019006a040c043827d0d3e016c14489b7041a116c172803987b22ffc37685b08033097c043827d006a040c1d6828909921cec34f8785023e0a0c05d82e506fe00641669091120620d443d803922c613fc0f88e79063d02ee081874b26c20ab417183ed20920ecc15c40af920600d40fd8102815b1d2c39181e10d2602b42e780c4810b1a8c15c4035810a00d404282f3010e09f434f82e5212224048909061015e08844af82890176047c06480ca81770b9412f82cd015e0884043827d0d3e4244481873d010a1e1408f84c30e3e00e4982891b057102be043827d0d3e0b94848890120c202bc04282f3282e0a246628e66815f0214043827d006a0dfa042c087015e0884a2d84cb0f1e047c3a4827d282e02d42349415257e0a241bd808502a635c41e887411202418405d8273036a061a05dc28904be03dc91d40af810e09f4057822900b60a0cb858288815f021c13e855103da051c14483d502260b74043827d0aa207b40a3805d0511021e08f80871a9608a42928127044233cc1414087824e08840bb828901ae040c06782f30472021c11480af05060b9422f80dc810f1acc0bb8289019e0bcc11c80d70176097c00781270442047c3a2878d01b603a4172838518d65a6404383f3208e2d5407e84810d220c141b6867928ea0a646e640cf81ae02ec12f8127044205dc1ca82ff0e36237406740d7824e047cae88393045202ec12f822102ee0a240ac9321111e224c44888bb22fe23e406b82f30cfe257c10a9699023717e408d40d7823e1d143c680b50d320f6412086b32d9a1aa406b8317179902ee09595d1017605dc14482cf0e3e049c110822905061a8424f845f2d92223c4318495082a224c8bf88bb072605dc05a84c30512047c0ac823f027613a44768fd3078619248c882af0d7a17e42ed9459057104ee3a28948825705dc38f8127044204ac05780ce82570a0c081812706aa088205dc71f05de049c110817705120bcc13083470cfe08e4686812b017608a419a8282825705dc14482f3024e0884ae88d0f045102ee0818289015e02ec1724127833608a4aab80db002e2374b5f80191dad047e08f817711ba04da08fc27d03a6049c114812b0206047c2fc85028257074c0938285045209f4398812b120622948c285e928c617e415c82ff04220884a0a941702be058c09b8419094200ac10381da82572bbc141412783a609f4bb78903114a04ac09381028257074cb59811e824f24048908903114a) (ReplayFast.packedGroup 6 0x1a6c6088f8b0b662234180868511c2101c439899507561ccc529404f80260a8c001878d0e9e003c13c8c030026000c2ba8b2d12a6013c9b392a919ba0e545be404f8026001c14288f90f96026c0d183f3208e14042898dce8097004c0018b830aea2c9422f9171112223e41ee8129153a295c9548395173101260098003000e160400980070a8a15d4091400b87ea098406881e91d6d0006009814f0002002c22a8048801700040058013029e1144024c0df0a8d002e009952d08020e82000c013029e0004a96854521f25624005822c808f004c0018220807b004c18380070006160201dc00316f500e600881e6806f160401ac01301be0c1c1c9857e80672864110401994124bc200bc0811431004e0198017002605dc00c8783006a11a4a0b92bd057a034c38b86f1097e1be41e183e3102e296c5508b79006e2b844fe82cd16d200e45ce85ad28d6389201cc9fd15c21a448f6861f0bf21c145d2403780265d5c01ac033002e004c0bb803500322e1c5268a9320ca23bc828866f17e500ce00b801302ee00d400c867d2d620b741e98b87149a1c5c34f803315a628bc98e866f2b3a5d340ae8161120a0e4c45d8037007220dc01e8acd093a2df420c808f069648240908c0b0162046201cc00f0bf230e420c8205156d00de0098177006a5ac45c3801900662b4c33789071002240c43d8835120a22ec51787172e9a07b498e81530e7a1a7c00b8a4d1336267c33e8b6b026613040ce84ff09f6068409c8437018606a48de880906160ac41a28ff31b6900ceb868012802f01c4009c0170076004c01c83f5006600dc1f48019008e03dc38b8816808f02d480692bf2b8a113c34c846907b20e5412b8d3301561f8c613813d22ae398427190088073006438b803b006e005c01983e90072205c07b82bb03262eda01cc033006e0fa401d801708d2006401c8081102d00ee00c80370d3e005c019867d005600ec16d8059008e292c38b873b137a293c1f490590786022c1228a51168a288c0214047803200dc34f80a3006500ee02389010f92006401b8017002600ccb9f927b149e2904a2d83e70076292a023c019006e1a7c01987ff0146290201bc017002600cc00c80371726011c57089fd0092042452d802b001a09cc38b973f0aea2de447a8d4d0259012600b92bf2b8a113c34c80b50026011c01b846907520f4404f4047802e012495f95c5089e127405a8013008e2ebc01b801917ce5ef41e88e21174a0f0c0254049808e004c01b8b93002e0064084802b001a016403784a32f75011e00b878f0e96011cbde802b001e0e1416d80590c0e592a023c74b002600dc5c980170f1e00645d2869d008e00ac0079333034e0e1416d80590aea181c8658369053a252a023c013006e005c00c92bf2b8a02d45f3823f093a101c227830907a2388418983c307b2071c550885d1ed62e742fc872301221dd201bc017002600cca2d8049008e013c0848a5b00b600dc02d8047002e004c5b4945b16f21e3c5d2805d15424ccc6ed8c6b0a4a17e425f8ed280bb004c5d2801728b608ec023805b0e96013c52d810916d22de43c7803300320bbc167840304c22e74348872311e6181cb4e8eb31086088a01bc78f232e4f6cab28561006e17e45ce8c6b108a204c550405b8026013c0848047002e2da4a2d8b7900322ebc39a8e9d11ea579c294887b174a5c54879404f808e005c009818f08d2006495f8039093a0204550804f175e3dac02585f927b62e92027c0330026011c00b846900722a8416780190e324afc25a8b6928b62de43c180ad173a118cbde8ba4808f005c009945b16f21f4c570803b87ea050201bc78f02a6158495d8c6b1541005e0098035170e1a7c0198019002e2e0c3988055002600d45c3801717061cc40198037120a1c3a01bc0350026005c5498b8700321a7c01988bb006e028c5264037806a006433e839507b25f24377803c802f004c01a8b870d3e00cc00c8017006e00ec5268047120a240c48088b70f922534549839507b22df493d804f16f62b4c29d81fb16d5013e6ed85f92b9a4cc2023c03503ea2e1a01bc013006a2e1c1f48032802f004c01a8b8700660fa400b803500262e1c01980190f06346c8048717006e2b4c39e87ff05a6135a01bc019006a00cc0098b87002e1c5c34f867d2666004454991bb0f5a253439c8237119245d45bf4017806a00cc0098b8707c6006438b80172666004440b401787ea004e0098033006a006433e871700da005c1c980892ba20fcc5b58ad3098226ac3a18a4d015e004454981bb2b75005e01a8b5d003201b438b899b133e1e0cbc288ef002e293405f845b006e2dec04480af2ba20fcc6a68a9316d6039456940378e2e5e1447b88bb10c61a8408e892b2f26085c10f852d0a6202e4921401780320f24bc288ef210600d45ae89ab15a6411c1f9808916f6020c04680871525004eaab8017033600cc00c804711ee23bc47c80371176420c3e58b6d0aea1784aab819b16da005c009801917a2292c1e492eb15a216645ad808714e224aa023c019033649ecba040378982006438b819b002600cc47b88f511de23e445d90830f9641d45db803715aa26ac5e88a4e806f555c0cd803300321e0c01b80f7152a0b3cb208bd11716293c8cb8153257500deaab80170336004c00c867d2d3217e435c869d0366))) (q (ReplayFast.packedGroup 6 0x464a8a0f08aa184400483fd08aa050c2a340098032004c13880050002325450784550c22005429f83fd0262061c07082790041000600c80090002380405491571e29000600c8001002600141168041029a0f92004c0010032004c1388005001202a4a3a822d127a0102004c019006a002c1ed80232a3a0022005c0010032004c01490cb2666002c126812f2541002e00983fb003e15a2000c019000200d400980050032002c64a82a7141e0054000802704e209e406c839304d22fb407c80992ab6059a005c0e30fe2028428e4001804e000c00c801303020004ae38a070182002c09a40278032001401483db0046009c8b3802f024a0026001800925a636ea017c00321b609dc00195c70e92436c087816501ee0fd406640298726410200dd5850461006600180190036161c27a802f2d6201641fa87d30052551496780311c0a00cc0af816d02d205ac05283271cc2363c76082df0ff2256a019c0030b0e200c5a78517076d00c6001878f002655640f988028053000c00c878f002600a40f982792eee1a92014c0030036161c00c802f2d6201643e983f500520012017c00300321a9400d80190f1e004c0b28563005b0c840154029806201fa00fc16502da066200dc0190036007c86d801b25a200b4002401f802605940b6816b219a00341ed80f705be302c0ee80c08037000c00c878f0026006c4ab83fd003e059402680bd0bd6003c015401f80061a9400c401b80321e3c009800500520a4405b801b038215b437886f90996007c016cd2d2079006e00d800480530014650801ba44e56047d54019800600142c28019005200b4017801a805b000c01480190b0a0014016802fab023252014c003003216146aa8957005a00bc1d88028805f000c2c2801912ae00b47ae97a31fa23f940028d55001a00bc5a1815700ee15347398af71a4900be00180190b0a255c0168f5d2f4603e40028d550026283c03b81872e6a11cc1cc4019800616140098033005e0024054813f0fe20062017c0030b0a00cc0178d9b1c3655146aa801304f2550c3ef87ed006e19a401c8dbb1dbe00a40b6816905fa003473992cf1a563f9201cc01301521fc411a4037802609e46aa8399084200a40548dba8067000c2c28d550026547404a82a5012e09e433b402faa4205ac09f8dba805b000c2c28f0b1aaa004c7ae818b1c364ed414880b704f20a8406a402980060fd400982a504f200148548e8d01320b14016810101e600a40b683fd05423252014c013001a0ce4022401b805e328408a8f0a803306bc1fd82fa8017004c00583d32d62017a005c00b00060b6c009800f072e161c1ff83da8017000c00985850016355400c400b802609c40018013065a0a942c283850e960b6c13c800f18d6300c00d80d106d2070414b829d03fe0a3433b809d00d2432c0858bcd0052002a00dc00f03ed00666359421274a0e143a58279001e0a94182840b058a19e42668299182e0f7a008c00316d100165db801100062e4c00283e90502059458e400580062edc00c8a07000900660018b9300261cf439c8ad505ea2e2a002c003000a2a5458e82cf066208a438c84f31725001600196b1163a2e4c1148013176e001402c8ad500d6293c975917f12124c045af4005976e1e3c00982a500321d2c63584d1000a0caa00cc00316da13045c9873b04521c5c5db96b1163a0fa4007878f0f06004c56a83f5022e0b4c9828b8b0e8e014469f887918ea234a000c74b057e1c8c218842b00021dda008c759171e00dc5c7801104520064019807102f6006a019c33100371ec45bd401980322dec26185732e362c7200cc74900e22f0420d84bf02a62dec38b8573149e486c2ab401180062e4a003c22100662d2c0128b1a8007004c1518019007613d40088039007a06943a88007000600fc1c981d305065b24208888d25120ae200cc0190022006c0128136807700ec46e80190022006c0e9403f8022011a01dc0110076040c00c80130ea20a8c3c683f3036e024a01dc0190eb2009400881cc8033237400882e50026006402480110026000c1108039003200442b781d30e6e5b6401f803b11220dd201dc013000e23a459f4019802204dc009800300220884008801305120b4c183837900060c0c01c800702b200ec0f683472642014c26180e9111a08e400c825a80770564169801305e20f8c01c83a7108e224467a40398022004c00382288037004c0df40118026001c0088bb7003623740df401b8026001c0088bb706f220e401e82f10006006c01c817b234d006e009800700220d8c58e8013000e00445db82f107c6006c2b980608037004c003803b0023004c0018011009e0de402588dd037e20e400d8cdd176630440ac8b168037004c01e874506f21e34006801b002a01e415580f11a660f5a027c0110e2e012c2ba801306f2001c00187a911ba06fc077805d149a13f4569404b80260044024c3f105e100e602b8105083500460bb80110026000c5ae801100722c5c1ee815914922ecc1ca868116c100e60088b6500222c5c01c80110026000c5ae40118026000c2ba800705461e34024874f0096013c02d805d052a00445698a9326ce23bc47c90830f960fcc0db809b0126021c526405d8026000c58d405b80260b1c1e18339068d013e027800f0e1a004c2ba800704f20cb414291df0986) (q (ReplayFast.packedGroup 5 0x3c16d8bff001610249f2906700c60d0c1fd80a711320ed2005c0010026001400183c317fe0b6c12e80b501620034005806700ca0cfc116400d8002004c006845300390036000801304ba09e400d822c800700040098003003e09e412e96a501be00140078283001a0044b5a84090912419c110846708020d0c1fd83710bf2114c11985d100ae0dcc09b852511722264766810309860212008c0010026003400180df000a02c40b9816b02de015c1b98137069e002a006c0010026000c00f82830d4e00ec11080df03a61cc4002800d247a0a22006d70d006d000e001800c800f0004009825d04f21082001c0130002001c12e80df04f200141ec801102e65ad40018b83149a5d6c5ae40118002004c00283d907a6037c152801d06920c341c08b2d08a608ac15580ed07ed002e19d8ddc800f001c002800d07b200540058685098e004200ac0010026037c01c40098026000406f80390061001e16480058002004c002800700e207e4544801504ba4afc8468a92800f004c0008005002a097c51d8685000e037c54e93830e6223bc8289751151d001e00280130002005412f801701be5c1454e40058026000400282a506190016000801300461d64002801f0bf20bbc12e8007001601c405a80330912101c4c0800905a20d62003c001000a004400c802128b6000c00f86851821001600080130032008c177800702062d6c353802516d6020421280052aa10096b828102800f004c00080230e621c4c3ac85f9000e0a0cba88905120622dc452875f0a4a009c01282f326860bfc16082c30ba20dca013c0010046001c141945b04421cc4ba889012242599c14440078002516c0118731004e2d74353800700aa2c6a003c0010d4e0bbca2d8759000e1cc4389802528f62932013d7050047004c011802703a62d9438c86a70052009452b86850796416417e8f8c8053074c59287c701f5009e00980df0001008e009800101be00a200cc4f505de00640158023002600043c8825d04f25ad415e8165257a4ed40bc86f10df201d2011c0130002009c0d840198002004c12e84f525324afc0138342800b1a1452540018026000400c878f004605942b180050059008e00c8001282a00ba00cc0230001001600c8001005e01f4002403b80260d2201cc5730f62130c9578042806f004c16e805707a60dac959400580260a9413c8005049a0be2001c003170d00d600187d28067000c1d24031800627f2017c0030b0d00a60018bae804f000c2c4402380061612010c00316f1007e001827c802b000c550400b8006296a004c0031739001613c82a507ee00841318234800300640098271000a) (ReplayFast.packedGroup 2 0x260004001800501be002c01b8137001a02d47d283c900122b1466e878f28b611a4b5f8007006a4bfc58c400d80260004005827904ba5a9406f800307860014204848908ce10041b893c10241002e000801304ba037c00183c3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37326 : (runProg 6 (evenMask 217) (s37326,get4 s37326 0) p37326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h79 h87 h96 h102 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37326 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R Z7775 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u87 Z950 87),Z4626,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u65 Z1700 65),Z5832,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7004,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z174 68),Z3726,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,Z5187,Z1127,Z1127⟩,⟨(R (R u102 Z1972 102) u110 110),Z6226,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2758 53),Z7181,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,Z5487,Z1313,Z1313⟩,⟨Z2216,Z6544,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R (R Z7382 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4370 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1422,(R (R Z5628 u32 32) u96 96),Z1422,Z1422⟩,⟨(R (R Z2449 u79 79) u103 103),Z6823,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3105,(R (R Z7538 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R (R Z7817 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4680,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,Z5954,Z1790,Z1790⟩,⟨Z2697,Z7038,Z2697,Z2697⟩⟩,⟨⟨(R Z249 u14 14),Z3775,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1175 87),(R (R Z5351 u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2039,Z6326,Z2039,Z2039⟩,⟨(R u53 Z2809 53),Z7208,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z543,Z4158,Z543,Z543⟩,⟨Z1334,(R (R Z5516 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2240,(R (R Z6626 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2973 121),Z7428,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4440 u32 32) u96 96),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1453,(R (R Z5644 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2489,Z6885,Z2489,Z2489⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (R Z7629 u64 64) u110 110) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5089 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6054,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z7093,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1215 87),Z5416,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2895,(R (R Z7264 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z580 68),(R Z4271 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨Z2285,(R Z6678 u47 47),Z2285,Z2285⟩,⟨(R u57 Z3014 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4460 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1499,(R Z5732 u103 103),Z1499,Z1499⟩,⟨Z2585,Z6917,Z2585,Z2585⟩,⟨Z3263,Z7691,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R Z5143 u103 103),Z1093,Z1093⟩,⟨(R u53 Z1887 53),Z6142,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2740 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3859,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2147 42),(R (R Z6489 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2921 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4328 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1387,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1387,Z1387⟩,⟨Z2334,Z6725,Z2334,Z2334⟩,⟨(R Z3074 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z903,(R Z4536 u103 103),Z903,Z903⟩,⟨(R Z1548 u96 96),Z5808,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2634,Z6940,Z2634,Z2634⟩,⟨Z3376,(R Z7728 u110 110),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,(R (R Z7790 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u87 Z961 87),Z4644,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u42 Z1720 42),Z5838,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2675,(R (R Z7015 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z181 1),Z3733,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1158 87),(R (R Z5327 u32 32) u96 96),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6246,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2781 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,Z5499,Z1319,Z1319⟩,⟨Z2221,Z6562,Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4408,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1430,(R (R Z5632 u32 32) u96 96),Z1430,Z1430⟩,⟨(R (R Z2453 u79 79) u103 103),Z6839,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7561 u47 47) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1814 u103 103),Z5978,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2704,(R Z7050 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z262 78),Z3782,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1179 87),(R Z5372 u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2053 u38 38),(R (R Z6348 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2833 117),(R Z7235 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4175,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R Z5520 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u42 Z2245 42),(R Z6638 u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2979 121),Z7436,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4446 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1471,(R (R Z5648 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6900 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1851 68),(R Z6086 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7118,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),Z5425,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2095 57),Z6422,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2906 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4294,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,Z5563,Z1368,Z1368⟩,⟨(R Z2291 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z869,(R (R Z4464 u32 32) u96 96),Z869,Z869⟩,⟨Z1509,(R Z5737 u103 103),Z1509,Z1509⟩,⟨Z2601,Z6924,Z2601,Z2601⟩,⟨Z3331,(R (R Z7696 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z5165,Z1107,Z1107⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z6166 u64 64) u128 128),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2744 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5460 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2156 42),Z6494,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z2929 57),Z7299,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4344,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1391,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z6756,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3078 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z913,(R Z4552 u103 103),Z913,Z913⟩,⟨(R u15 Z1569 15),Z5814,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,(R (R Z6945 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3385,(R Z7738 u47 47),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7796 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4655,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1750 102),Z5847,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,(R (R Z7026 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1163 87),(R (R Z5343 u32 32) u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1990,(R Z6278 u110 110),Z1990,Z1990⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7193,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,⟨Z1326,Z5505,Z1326,Z1326⟩,⟨Z2225,(R (R Z6567 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7400,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1442 u96 96),(R (R Z5636 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2469,(R (R Z6862 u64 64) u128 128),Z2469,Z2469⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,(R (R Z7837 u47 47) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4716,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨Z2709,Z7071,Z2709,Z2709⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3787,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1195,Z5399,Z1195,Z1195⟩,⟨(R u102 Z2068 102),Z6362,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7247 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4183,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1343,(R Z5538 u103 103),Z1343,Z1343⟩,⟨(R u42 Z2255 42),(R (R Z6652 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3000 57),(R Z7449 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z811,(R (R Z4450 u32 32) u96 96),Z811,Z811⟩,⟨Z1476,(R (R Z5652 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6905,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7666 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3613,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1076,(R (R Z5121 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1859 68),Z6102,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7124 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2910 u128 128),(R Z7279 u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z595,Z4309,Z595,Z595⟩,⟨Z1374,Z5576,Z1374,Z1374⟩,⟨Z2295,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z7481,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z888,(R (R Z4468 u32 32) u96 96),Z888,Z888⟩,⟨Z1531,(R Z5746 u103 103),Z1531,Z1531⟩,⟨Z2608,(R Z6929 u47 47),Z2608,Z2608⟩,⟨Z3352,Z7707,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3707,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,Z5174,Z1116,Z1116⟩,⟨(R u102 Z1951 102),Z6182,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2749 117),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1290,Z5473,Z1290,Z1290⟩,⟨(R u42 Z2161 42),(R Z6517 u110 110),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2933 121),(R Z7304 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4352,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1396,(R (R Z5620 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2351,Z6781,Z2351,Z2351⟩,⟨Z3094,Z7520,Z3094,Z3094⟩⟩,⟨⟨Z917,Z4600,Z917,Z917⟩,⟨(R u87 Z1594 87),Z5818,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2661,(R Z6979 u47 47),Z2661,Z2661⟩,⟨Z3418,(R (R Z7753 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7807 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4660,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1777,Z5852,Z1777,Z1777⟩,⟨Z2689,(R Z7034 u47 47),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1167 87),(R (R Z5347 u32 32) u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2002 u47 47),Z6298,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7198 u110 110),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z517,(R (R Z4137 u32 32) u96 96),Z517,Z517⟩,⟨Z1330,(R (R Z5512 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z7415,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4436 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1446 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R (R Z6880 u64 64) u110 110) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R (R Z7843 u47 47) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4732,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,(R (R Z7081 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u15 Z290 15),Z3797,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5411,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2073,Z6378,Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R Z7254 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4261 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1348,Z5551,Z1348,Z1348⟩,⟨Z2273,(R (R Z6670 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R Z7458 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4456 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1495,(R Z5726 u103 103),Z1495,Z1495⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,⟨(R Z3258 u128 128),(R (R (R Z7684 u64 64) u110 110) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3641,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R (R Z5125 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z6118,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z7132,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3840,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2138 42),Z6462,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2917 57),(R (R Z7287 u47 47) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4317 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1379,Z5584,Z1379,Z1379⟩,⟨(R Z2319 u47 47),(R (R Z6712 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3052,(R (R (R Z7485 u64 64) u110 110) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z895,(R Z4530 u103 103),Z895,Z895⟩,⟨(R u78 Z1543 78),(R Z5752 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,Z6936,Z2613,Z2613⟩,⟨Z3359,(R (R Z7722 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,Z5182,Z1123,Z1123⟩,⟨(R u102 Z1963 102),Z6213,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2753,Z7176,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z3878,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5483,Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R (R Z6530 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4364,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1415 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2430,Z6801,Z2430,Z2430⟩,⟨(R Z3101 u128 128),Z7526,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z942 u23 23),Z4616,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u65 Z1689 65),Z5828,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6995,Z2666,Z2666⟩,⟨Z3425,(R (R Z7763 u47 47) u110 110),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R (R Z7781 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u87 Z954 87),Z4628,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1703 65),Z5834,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,(R Z7006 u47 47),Z2671,Z2671⟩⟩,⟨⟨Z175,Z3727,Z175,Z175⟩,⟨Z1128,Z5188,Z1128,Z1128⟩,⟨(R u102 Z1973 102),(R (R Z6229 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2760 53),Z7183,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1315,Z5490,Z1315,Z1315⟩,⟨Z2217,Z6549,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4372 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1423,(R (R Z5629 u32 32) u96 96),Z1423,Z1423⟩,⟨(R Z2450 u79 79),Z6824,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7551 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R (R Z7822 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4683,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,Z5962,Z1799,Z1799⟩,⟨Z2698,Z7042,Z2698,Z2698⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3776,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1176 87),(R Z5365 u103 103),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2040,(R Z6334 u110 110),Z2040,Z2040⟩,⟨(R u53 Z2817 53),(R Z7212 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4170,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1335,(R (R Z5517 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2241,(R (R Z6628 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2974 121),(R Z7431 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z758,(R (R Z4442 u32 32) u96 96),Z758,Z758⟩,⟨Z1455,(R (R Z5645 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,⟨(R Z3206 u128 128),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5096,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6062,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3809,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1218 87),Z5417,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6402,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2897,Z7266,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z581 68),(R Z4272 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,Z5558,Z1364,Z1364⟩,⟨Z2287,Z6682,Z2287,Z2287⟩,⟨(R u57 Z3015 57),Z7469,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4461 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1500,(R Z5733 u103 103),Z1500,Z1500⟩,⟨Z2598,Z6920,Z2598,Z2598⟩,⟨Z3317,Z7692,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,(R Z5147 u103 103),Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z6150,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3860,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R Z5455 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2149 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2922 57),Z7295,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4336,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1388,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1388,Z1388⟩,⟨Z2336,(R (R Z6730 u64 64) u128 128),Z2336,Z2336⟩,⟨(R Z3075 u64 64),Z7502,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z905,(R Z4548 u103 103),Z905,Z905⟩,⟨Z1553,Z5810,Z1553,Z1553⟩,⟨Z2635,Z6941,Z2635,Z2635⟩,⟨Z3378,(R (R (R Z7729 u64 64) u110 110) u128 128),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R (R Z7791 u47 47) u110 110),(R u1 Z15 1)⟩,⟨Z967,Z4647,Z967,Z967⟩,⟨(R u42 Z1726 42),Z5839,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2677,(R (R Z7021 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z182 1),Z3735,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1160 87),(R Z5329 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1978,Z6254,Z1978,Z1978⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7190,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3910,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1320,Z5500,Z1320,Z1320⟩,⟨Z2222,Z6564,Z2222,Z2222⟩,⟨Z2946,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z707 15),Z4414,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1435,(R (R Z5633 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2454,Z6843,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4707,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,Z5982,Z1815,Z1815⟩,⟨Z2705,(R (R Z7052 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3783,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u87 Z1180 87),Z5386,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,Z6350,Z2055,Z2055⟩,⟨(R u117 Z2834 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4176,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R Z5533 u103 103),Z1339,Z1339⟩,⟨Z2248,(R Z6642 u47 47),Z2248,Z2248⟩,⟨(R u121 Z2981 121),Z7439,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4447 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1472,(R (R Z5649 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2506 u110 110) u128 128),Z6901,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7647,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3601,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5118 u32 32) u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1853 68),Z6094,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7120,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5428,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6430,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2907 u128 128),(R Z7274 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4296,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,Z5564,Z1370,Z1370⟩,⟨(R Z2292 u106 106),(R Z6694 u110 110),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3029 121),(R Z7475 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z882,(R (R Z4465 u32 32) u96 96),Z882,Z882⟩,⟨Z1518,(R Z5738 u103 103),Z1518,Z1518⟩,⟨Z2602,Z6925,Z2602,Z2602⟩,⟨Z3337,(R Z7701 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1113,Z5166,Z1113,Z1113⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z6168 u64 64) u128 128),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2745 117),(R Z7163 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5461 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2157 42),Z6498,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2930 121),Z7300,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4346,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1392,(R (R Z5617 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6759,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3086,Z7516,Z3086,Z3086⟩⟩,⟨⟨Z914,Z4596,Z914,Z914⟩,⟨(R u15 Z1572 15),Z5815,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2658,(R (R Z6958 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3413,(R (R Z7740 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7797,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4656,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z5848,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,(R (R Z7030 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1164 87),(R (R Z5344 u32 32) u96 96),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1996,Z6286,Z1996,Z1996⟩,⟨(R u117 Z2786 117),Z7194,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4128,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1327,Z5506,Z1327,Z1327⟩,⟨Z2228,(R (R Z6568 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z7401,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1443 u96 96),(R (R Z5637 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2472,(R (R Z6868 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3158,(R (R Z7587 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3572,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4719,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z6006,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2710,Z7072,Z2710,Z2710⟩⟩,⟨⟨(R u102 Z270 102),Z3789,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1198,Z5405,Z1198,Z1198⟩,⟨(R u102 Z2070 102),Z6366,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7250,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4187,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,(R Z5539 u103 103),Z1344,Z1344⟩,⟨(R u42 Z2256 42),Z6654,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3001 57),(R Z7450 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4452 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1479,(R Z5719 u103 103),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6907,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3237 u47 47),(R (R Z7672 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1077,(R (R Z5122 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u68 Z1860 68),Z6106,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z7126,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2911 u128 128),(R Z7280 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨Z1375,Z5581,Z1375,Z1375⟩,⟨Z2302,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2302,Z2302⟩,⟨(R u121 Z3039 121),(R (R Z7482 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z889,(R Z4520 u103 103),Z889,Z889⟩,⟨(R u78 Z1532 78),(R Z5748 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2609,(R (R Z6931 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3353,(R Z7708 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3710,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,Z5175,Z1119,Z1119⟩,⟨(R u102 Z1954 102),Z6194,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2750 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,Z5477,Z1291,Z1291⟩,⟨(R u42 Z2162 42),(R Z6518 u110 110),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2934 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4354,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1398,(R (R Z5621 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u42 Z2354 42),Z6787,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3098,(R (R Z7521 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z938 u23 23),Z4604,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u87 Z1597 87),Z5819,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2662,(R (R Z6981 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3420,Z7757,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R (R Z7811 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4668,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z5866,Z1782,Z1782⟩,⟨Z2692,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z219 65),Z3760,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1169 87),(R (R Z5348 u32 32) u96 96),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2003 u47 47),Z6310,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,(R Z7199 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z535,(R (R Z4138 u32 32) u96 96),Z535,Z535⟩,⟨Z1331,(R (R Z5513 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2237,(R (R Z6597 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7418,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4437 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1447,(R (R Z5641 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3181 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),Z6030,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,Z7087,Z2716,Z2716⟩⟩,⟨⟨(R Z304 u23 23),Z3800,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1209 87),Z5412,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2076,(R Z6386 u110 110),Z2076,Z2076⟩,⟨(R Z2881 u64 64),(R (R Z7256 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4262 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z5553,Z1349,Z1349⟩,⟨Z2274,(R (R Z6672 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u57 Z3011 57),(R (R Z7460 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4457 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1496,(R Z5729 u103 103),Z1496,Z1496⟩,⟨Z2576,(R Z6913 u110 110),Z2576,Z2576⟩,⟨(R Z3259 u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5126 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1871,Z6126,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7134 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2140 42),Z6466,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2918 57),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z619,(R (R Z4318 u32 32) u96 96),Z619,Z619⟩,⟨Z1381,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1381,Z1381⟩,⟨Z2320,Z6714,Z2320,Z2320⟩,⟨Z3061,(R Z7486 u47 47),Z3061,Z3061⟩⟩,⟨⟨Z897,(R Z4531 u103 103),Z897,Z897⟩,⟨Z1544,Z5790,Z1544,Z1544⟩,⟨Z2621,Z6937,Z2621,Z2621⟩,⟨Z3372,(R Z7723 u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,Z5183,Z1124,Z1124⟩,⟨(R u102 Z1966 102),(R Z6218 u110 110),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2754 53),Z7178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5484,Z1305,Z1305⟩,⟨(R Z2212 u47 47),(R (R Z6532 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),Z7365,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4367,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1418,(R (R Z5625 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2433,(R (R Z6805 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3102,(R Z7527 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u87 Z944 87),Z4619,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u65 Z1692 65),Z5829,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6997 u110 110),Z2667,Z2667⟩,⟨Z3427,(R (R (R Z7765 u64 64) u110 110) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R (R Z7786 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u87 Z956 87),Z4638,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1706,Z5835,Z1706,Z1706⟩,⟨Z2672,(R (R Z7008 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1156 87),Z5190,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6232 u64 64) u128 128),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2762 53),(R Z7184 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1316,Z5491,Z1316,Z1316⟩,⟨Z2219,Z6550,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4380 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1424,(R (R Z5630 u32 32) u96 96),Z1424,Z1424⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6828 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7556 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R Z7826 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4688,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5966,Z1805,Z1805⟩,⟨Z2701,Z7047,Z2701,Z2701⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3778,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u87 Z1177 87),(R Z5369 u103 103),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,Z6342,Z2047,Z2047⟩,⟨(R u53 Z2818 53),(R Z7224 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4171,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1336,(R (R Z5518 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨(R u121 Z2976 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4444 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1469,(R (R Z5646 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R Z2501 u110 110) u128 128),Z6895,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7633,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5099,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6078,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z7108,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R (R Z5418 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6410,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2901,Z7267,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z583 68),Z4282,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1366,Z5560,Z1366,Z1366⟩,⟨(R Z2289 u106 106),(R (R Z6685 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3026 121),(R Z7470 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z859,(R (R Z4462 u32 32) u96 96),Z859,Z859⟩,⟨Z1505,(R Z5734 u103 103),Z1505,Z1505⟩,⟨Z2599,Z6922,Z2599,Z2599⟩,⟨Z3321,(R Z7693 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,Z5159,Z1101,Z1101⟩,⟨(R u53 Z1891 53),(R Z6154 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R Z5456 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2151 42),(R (R Z6491 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2927 57),Z7297,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4338,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1389,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6734,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3076,Z7503,Z3076,Z3076⟩⟩,⟨⟨Z908,(R Z4549 u103 103),Z908,Z908⟩,⟨(R u15 Z1565 15),Z5812,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2639,(R Z6942 u110 110),Z2639,Z2639⟩,⟨Z3380,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u1 Z17 1)⟩,⟨Z970,Z4651,Z970,Z970⟩,⟨(R Z1735 u38 38),Z5842,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2678,(R Z7023 u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z186 1),Z3737,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1161 87),Z5336,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1981,Z6270,Z1981,Z1981⟩,⟨(R u117 Z2783 117),Z7191,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3914,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨Z2223,(R (R Z6565 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4416,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1436,(R (R Z5634 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2465,(R (R Z6847 u64 64) u128 128),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z7832 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4708,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1816 u103 103),Z5990,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2706,Z7053,Z2706,Z2706⟩⟩,⟨⟨(R u102 Z264 102),Z3784,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u87 Z1181 87),Z5387,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2056 u38 38),Z6354,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7238,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4179,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,(R Z5534 u103 103),Z1340,Z1340⟩,⟨(R u42 Z2253 42),Z6646,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z2998 u106 106),(R Z7440 u110 110),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4448 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1473,(R (R Z5650 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6902,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3233 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3602,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),Z7122,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6434 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R Z7275 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z590 68),Z4300,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5569,Z1372,Z1372⟩,⟨Z2293,(R (R (R Z6697 u64 64) u110 110) u128 128),Z2293,Z2293⟩,⟨(R u121 Z3036 121),(R Z7476 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,(R (R Z4466 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5741 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2606,Z6927,Z2606,Z2606⟩,⟨Z3341,(R Z7702 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,Z5170,Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3868,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1282,(R Z5462 u103 103),Z1282,Z1282⟩,⟨(R u42 Z2159 42),Z6501,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2931 121),Z7302,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4348,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1393,(R (R Z5618 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2347,(R Z6761 u47 47),Z2347,Z2347⟩,⟨Z3088,Z7517,Z3088,Z3088⟩⟩,⟨⟨Z915,Z4598,Z915,Z915⟩,⟨(R u87 Z1590 87),Z5816,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2659,Z6964,Z2659,Z2659⟩,⟨Z3415,(R Z7745 u47 47),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7801,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4657,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨Z2683,(R (R Z7031 u47 47) u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1165 87),(R (R Z5345 u32 32) u96 96),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z1998 u47 47),(R (R Z6290 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7195,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4132,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1328,Z5507,Z1328,Z1328⟩,⟨Z2233,Z6581,Z2233,Z2233⟩,⟨(R u57 Z2951 57),(R Z7407 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4433 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1444,(R (R Z5638 u32 32) u96 96),Z1444,Z1444⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3178,(R (R Z7596 u64 64) u128 128),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4724,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R Z6014 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,Z7075,Z2713,Z2713⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3791,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5407,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u102 Z2071 102),Z6370,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),Z4254,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R Z5540 u103 103),Z1346,Z1346⟩,⟨(R u42 Z2258 42),(R Z6658 u110 110),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3002 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4454 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1485,(R Z5722 u103 103),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6908,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3256,(R (R Z7677 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1079,(R (R Z5123 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u68 Z1862 68),Z6110,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1251 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4314,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1377,Z5582,Z1377,Z1377⟩,⟨(R Z2316 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z3040 121),(R (R Z7483 u47 47) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z890,(R Z4524 u103 103),Z890,Z890⟩,⟨(R u78 Z1534 78),(R Z5749 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2610,Z6933,Z2610,Z2610⟩,⟨Z3355,(R (R Z7711 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3712,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,Z5176,Z1120,Z1120⟩,⟨(R u102 Z1957 102),Z6197,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2751 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5478,Z1299,Z1299⟩,⟨Z2189,(R Z6519 u110 110),Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4358,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1403,(R (R Z5622 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u42 Z2360 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3099 u128 128),Z7522,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z940 u23 23),Z4612,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5820,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2663,Z6982,Z2663,Z2663⟩,⟨Z3422,(R (R Z7758 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z5868,Z1788,Z1788⟩,⟨Z2693,(R (R Z7036 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z225,Z3762,Z225,Z225⟩,⟨(R u87 Z1172 87),(R (R Z5349 u32 32) u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4140 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1332,(R (R Z5514 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2238,(R (R Z6600 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z7421,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4438 u32 32) u96 96),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1450,(R (R Z5642 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2485,(R (R Z6883 u64 64) u128 128),Z2485,Z2485⟩,⟨(R Z3182 u64 64),(R (R Z7622 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5077 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z6034,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,Z7089,Z2717,Z2717⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3801,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u87 Z1211 87),Z5413,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2081 u103 103),Z6394,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2882,Z7260,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4263 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,Z5555,Z1358,Z1358⟩,⟨Z2276,(R Z6673 u110 110),Z2276,Z2276⟩,⟨(R u57 Z3012 57),Z7462,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4458 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1497,(R Z5730 u103 103),Z1497,Z1497⟩,⟨Z2581,(R Z6914 u47 47),Z2581,Z2581⟩,⟨(R Z3260 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z5140 u103 103),Z1090,Z1090⟩,⟨(R u53 Z1883 53),Z6130,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2738 117),Z7135,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2141 42),(R Z6478 u110 110),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2919 57),(R Z7290 u47 47),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4320 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1384,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1384,Z1384⟩,⟨(R Z2321 u47 47),Z6716,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3072,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z899,(R Z4532 u103 103),Z899,Z899⟩,⟨(R u78 Z1545 78),Z5793,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩,⟨Z3373,(R (R Z7726 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3721,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,Z5184,Z1125,Z1125⟩,⟨(R u102 Z1969 102),(R Z6222 u47 47),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5485,Z1310,Z1310⟩,⟨Z2213,Z6534,Z2213,Z2213⟩,⟨(R u121 Z2939 121),(R Z7367 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4368,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1419 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2439,(R (R Z6817 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3103 u128 128),Z7529,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z945,Z4620,Z945,Z945⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z6998 u47 47),Z2668,Z2668⟩,⟨Z3428,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7788 u47 47),(R u1 Z13 1)⟩,⟨Z958,Z4642,Z958,Z958⟩,⟨Z1712,Z5837,Z1712,Z1712⟩,⟨Z2674,Z7010,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z180 1),Z3730,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1157 87),(R (R Z5314 u32 32) u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6234,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2780 117),(R Z7185 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3885,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1317,Z5498,Z1317,Z1317⟩,⟨Z2220,(R Z6554 u110 110),Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z7392 u47 47) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4398,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1429,(R (R Z5631 u32 32) u96 96),Z1429,Z1429⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6838 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7560 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R (R Z7827 u47 47) u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1813 u103 103),Z5974,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2703,Z7048,Z2703,Z2703⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3780,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1178 87),(R Z5371 u103 103),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2052 u38 38),(R (R Z6346 u64 64) u128 128),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2820 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,Z4172,Z546,Z546⟩,⟨Z1337,(R (R Z5519 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u42 Z2243 42),Z6634,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2977 121),Z7434,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4445 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1470,(R (R Z5647 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6897 u110 110),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7642 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5102 u32 32) u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1848 68),Z6082,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R Z5420 u103 103),Z1224,Z1224⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6412,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2904,(R Z7269 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z586 68),Z4291,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,Z5562,Z1367,Z1367⟩,⟨(R Z2290 u106 106),(R (R Z6686 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3027 121),(R Z7471 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z864,(R (R Z4463 u32 32) u96 96),Z864,Z864⟩,⟨Z1507,(R Z5736 u103 103),Z1507,Z1507⟩,⟨Z2600,Z6923,Z2600,Z2600⟩,⟨Z3325,Z7695,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,Z5164,Z1103,Z1103⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6162,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2743 117),(R Z7159 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3862,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R Z5458 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2154 42),(R (R Z6492 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2928 57),Z7298,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4340,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1390,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R (R Z6747 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3077 u64 64),Z7507,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z911,(R Z4551 u103 103),Z911,Z911⟩,⟨Z1566,Z5813,Z1566,Z1566⟩,⟨Z2648,(R Z6943 u47 47),Z2648,Z2648⟩,⟨Z3382,(R (R Z7732 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4652,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1744 102),Z5843,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2679,(R Z7024 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1162 87),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1984,Z6274,Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z7192,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z3922 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,Z5504,Z1325,Z1325⟩,⟨Z2224,(R (R Z6566 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7398,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1441 u96 96),(R (R Z5635 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2467,(R (R Z6855 u64 64) u128 128),Z2467,Z2467⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1817 u103 103),Z5994,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2707,Z7068,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z268 78),Z3786,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1182,Z5389,Z1182,Z1182⟩,⟨(R u102 Z2067 102),Z6358,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2843 117),(R Z7245 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4181,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,(R Z5536 u103 103),Z1341,Z1341⟩,⟨(R u42 Z2254 42),(R (R Z6650 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2999,(R (R Z7443 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4449 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1474,(R (R Z5651 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6904,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3603,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z7123,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6442,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4303,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,Z5572,Z1373,Z1373⟩,⟨(R Z2294 u106 106),(R (R (R Z6698 u64 64) u110 110) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),(R (R Z7478 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,(R (R Z4467 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5745 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2607,(R Z6928 u110 110),Z2607,Z2607⟩,⟨Z3351,(R (R Z7704 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3696,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,Z5171,Z1115,Z1115⟩,⟨(R u117 Z1917 117),Z6178,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R (R Z7167 u47 47) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5463 u103 103),Z1288,Z1288⟩,⟨(R u42 Z2160 42),Z6502,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2932 121),(R Z7303 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4350,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,(R (R Z5619 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u42 Z2349 42),(R (R Z6763 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3092,(R Z7518 u110 110),Z3092,Z3092⟩⟩,⟨⟨Z916,Z4599,Z916,Z916⟩,⟨Z1592,Z5817,Z1592,Z1592⟩,⟨Z2660,(R (R Z6970 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3417,(R (R Z7747 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R Z7802 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4659,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1771,Z5851,Z1771,Z1771⟩,⟨Z2684,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z214 65),Z3758,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1166 87),(R (R Z5346 u32 32) u96 96),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2001 u47 47),Z6294,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2788 117),Z7197,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4136,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1329,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1329,Z1329⟩,⟨Z2234,(R Z6592 u47 47),Z2234,Z2234⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7409,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4434 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1445 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7602 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4731,Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z7076,Z2714,Z2714⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨(R Z1205 u23 23),Z5409,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u102 Z2072 102),Z6374,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2878,(R Z7253 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),Z4258,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5541 u103 103),Z1347,Z1347⟩,⟨Z2267,Z6666,Z2267,Z2267⟩,⟨(R u57 Z3003 57),Z7456,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4455 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1487,(R Z5724 u103 103),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6909,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3257,(R (R Z7681 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1081,(R (R Z5124 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u68 Z1863 68),Z6114,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z7131,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3839,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2137 42),Z6454,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2916 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4316,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1378,Z5583,Z1378,Z1378⟩,⟨(R Z2318 u47 47),(R (R Z6710 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3041 121),(R Z7484 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z892,(R Z4528 u103 103),Z892,Z892⟩,⟨(R u78 Z1536 78),(R Z5750 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,⟨Z3357,(R (R Z7717 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3716,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,Z5179,Z1122,Z1122⟩,⟨(R u102 Z1962 102),Z6206,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2752 117),Z7173,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5479,Z1300,Z1300⟩,⟨Z2198,(R (R Z6529 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2936 121),Z7343,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4362,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1404,(R (R Z5623 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2428,Z6797,Z2428,Z2428⟩,⟨(R Z3100 u128 128),Z7525,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z941,Z4614,Z941,Z941⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z6991 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3424,(R (R Z7762 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4676,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z5871,Z1789,Z1789⟩,⟨Z2694,Z7037,Z2694,Z2694⟩⟩,⟨⟨Z228,Z3763,Z228,Z228⟩,⟨(R u87 Z1174 87),(R (R Z5350 u32 32) u96 96),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2038,Z6322,Z2038,Z2038⟩,⟨(R u53 Z2808 53),Z7202,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4148 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1333,(R (R Z5515 u32 32) u96 96),Z1333,Z1333⟩,⟨Z2239,(R Z6614 u110 110),Z2239,Z2239⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4439 u32 32) u96 96),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1452,(R (R Z5643 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2487,Z6884,Z2487,Z2487⟩,⟨Z3183,(R (R Z7626 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7848 u64 64) u128 128),Z88⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5079,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1834 4),Z6042,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,Z7090,Z2718,Z2718⟩⟩,⟨⟨Z334,Z3803,Z334,Z334⟩,⟨(R u87 Z1212 87),Z5414,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2083,(R (R Z6398 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z7262 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4264 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1362,Z5556,Z1362,Z1362⟩,⟨Z2278,(R Z6674 u110 110),Z2278,Z2278⟩,⟨(R u57 Z3013 57),(R Z7464 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4459 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1498,(R Z5731 u103 103),Z1498,Z1498⟩,⟨Z2582,(R (R Z6916 u64 64) u128 128),Z2582,Z2582⟩,⟨(R Z3261 u128 128),Z7689,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1092,(R Z5142 u103 103),Z1092,Z1092⟩,⟨(R u53 Z1885 53),Z6134,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3858,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2145 42),Z6486,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2920 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4326 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1386,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1386,Z1386⟩,⟨Z2332,Z6719,Z2332,Z2332⟩,⟨(R Z3073 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z901,(R Z4534 u103 103),Z901,Z901⟩,⟨(R u78 Z1546 78),Z5795,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z3375,(R (R Z7727 u47 47) u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3722,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,Z5185,Z1126,Z1126⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6224 u47 47),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2757 53),Z7180,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,Z5486,Z1311,Z1311⟩,⟨(R Z2215 u47 47),Z6542,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4369 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1420 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2448 u103 103),Z6820,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3104 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u87 Z948 87),Z4624,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u65 Z1698 65),Z5831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R (R Z7000 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3460,(R (R Z7768 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37326 ok37326)
