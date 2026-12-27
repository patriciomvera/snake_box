import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 8560118000500578123808) (lf 90117)) (node (lf 88521290481808) (lf 138546787385372) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286981) (lf 9372081016405773746266) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 936833390257324044) (lf 893027) (lf 893027))) (node (node (lf 1646737) (lf 1089564) (lf 1153035865627951152) (lf 1646737)) (node (lf 11745468587) (lf 8043744281021662281772) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 124807857881108) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056439) (lf 6124994650483552600078) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 117654187327542) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885015) (lf 140754334023716) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 936836688792256532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025429) (lf 10603446300) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148511) (lf 14630518874) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 1044959921273897028) (lf 6510288977) (lf 6510288977)) (node (lf 3277083) (lf 7305658333195195957270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3391845) (lf 7674737335355692335136) (lf 1597573)) (node (lf 11342749859) (lf 102265185058846) (lf 11342749859) (lf 11342749859)) (node (lf 5302231115) (lf 124805710135308) (lf 5302231115) (lf 5302231115)) (node (lf 1126029664382959786) (lf 855774093314916364) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 42334217805837) (lf 86870344859678) (lf 7969885255928744820796) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 7600896323561772761134) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761491) (lf 1022435872735952918) (lf 1761491) (lf 1761491)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171548823) (lf 17046683655) (lf 118208171548823) (lf 118208171548823)) (node (lf 12617973924) (lf 112162668904506) (lf 12617973924) (lf 12617973924)) (node (lf 120410684874907) (lf 1022418282294476848) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204511772862) (lf 140748628738068) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1302559) (lf 11677319196) (lf 1302559) (lf 1302559)) (node (lf 139650796044446) (lf 138553901154406) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 140752723837016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3506539) (lf 8560136017098110894116) (lf 1613957)) (node (lf 127005338443943) (lf 8043708244528061857822) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140365) (lf 124804099375118) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 882808885621522444) (lf 16980484269) (lf 16980484269))) (node (node (lf 113811198713999) (lf 1026916381478387758) (lf 8117504250012521594950) (lf 113811198713999)) (node (lf 34637904994343) (lf 8486430111093989425198) (lf 34637904994343) (lf 34637904994343)) (node (lf 14765670596) (lf 1130524463084568602) (lf 14765670596) (lf 14765670596)) (node (lf 2039929) (lf 7969849201842958352398) (lf 2039929) (lf 2039929))) (node (node (lf 5973155865) (lf 117656804655190) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 9371909862027747311674) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718491165) (lf 1022421581366280248) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 882809985133166612) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 1135009369000722460) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 9150548944137946316878) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 990869989521211404) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522871) (lf 8117396139432208695322) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3375485) (lf 7674701309857208188966) (lf 598033)) (node (lf 7046832169) (lf 94564442882092) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 1130524462279262222) (lf 5436465223) (lf 5436465223)) (node (lf 17248690353) (lf 990906273405468684) (lf 17248690353) (lf 17248690353))) (node (node (lf 3288473613) (lf 12482723847) (lf 3288473613) (lf 3288473613)) (node (lf 792729753094504590) (lf 13825065014) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804116066455) (lf 1130522264463933472) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186392) (lf 720660604922314772) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 102815008776331) (lf 125353386082400) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 139651667968076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107619407) (lf 1044938474623098940) (lf 6107619407) (lf 6107619407)) (node (lf 3293455) (lf 6936669408524805292054) (lf 3293455) (lf 3293455))) (node (node (lf 855771900802187414) (lf 113256140750876) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 17180033036) (lf 15638257893) (lf 15638257893)) (node (lf 3342661) (lf 6494001599448057430048) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 7674692299359418548256) (lf 155655)) (node (lf 11208532131) (lf 1135032458745249820) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1144050653250650208) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 747685501624123404) (lf 811051) (lf 811051))) (node (node (lf 7379454317793767374980) (lf 119855693643804) (lf 1153049059767681072) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 9371927868729675431980) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502292496) (lf 138003473989652) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056419) (lf 8117243010447808053262) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1035947767908483126) (lf 1466531) (lf 1466531)) (node (lf 16711885001) (lf 1130506871703568422) (lf 16711885001) (lf 16711885001)) (node (lf 141304224653533) (lf 140748226035732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 86867861291036) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216705567) (lf 138553095848026) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 1022435875957178438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 1153018271696814102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7969930276531855818784) (lf 1204363)) (node (lf 15369281699) (lf 9150422816960100646942) (lf 15369281699) (lf 15369281699)) (node (lf 13893214411) (lf 124807186710540) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 855775192826560524) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136196747268) (lf 11543814188) (lf 8117540273311982485564) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 113261375242286) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698602707) (lf 1022405086678351898) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 6936723447322287325198) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 963883578881130574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 12483035194) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 1130507971886301232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249050873) (lf 972874282441244692) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214846491) (lf 113254932594716) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 140754334482524) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3359091) (lf 7969786164642314584102) (lf 319495)) (node (lf 1035920284480454790) (lf 963857188119035934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 1022407284896333838) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1044938474622779404) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198828687) (lf 1105974) (lf 1153042464845299792) (lf 113811198828687)) (node (lf 34637770711055) (lf 9371927869829187059758) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973401671) (lf 1022408385615937568) (lf 5973401671) (lf 5973401671)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 1117010364392734806) (lf 12416458905) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 9371927876426256826426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 1022438074040942648) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 1044939574134423572) (lf 3293449) (lf 3293449))) (node (node (lf 4228112399) (lf 14630469660) (lf 4228112399) (lf 4228112399)) (node (lf 13758963909) (lf 9150566958536455831630) (lf 13758963909) (lf 13758963909)) (node (lf 1044962122311188646) (lf 90162369560588) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3359035) (lf 7674701303260138422298) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 8560262118987189125158) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 113261241024556) (lf 12416524455) (lf 12416524455)) (node (lf 5302181903) (lf 124804636262420) (lf 5302181903) (lf 5302181903)) (node (lf 140753327751344) (lf 140752253059084) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5436219409) (lf 963872583764852794) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 15301640246) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 140752723378208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058409375531192) (lf 855768595756695572) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073868939) (lf 138547525812320) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 125358150811726) (lf 1548349) (lf 1548349)) (node (lf 6107553823) (lf 140754334220348) (lf 6107553823) (lf 6107553823)) (node (lf 3227925) (lf 1153006177068728342) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 1135020364117164060) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1135024762163822678) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 792716001010696204) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 7969741125347505913888) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 1153024869437767712) (lf 286731)) (node (lf 12013854883) (lf 1144052852273938460) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 138001326563388) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 855771894291628044) (lf 2056429) (lf 2056429))) (node (node (lf 1812062219) (lf 126452897726492) (lf 8117423177522647384120) (lf 1812062219)) (node (lf 12550758539) (lf 927837185984872494) (lf 12550758539) (lf 12550758539)) (node (lf 114912858316945) (lf 1022405086409916438) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859763) (lf 7010456380421731205134) (lf 1859763) (lf 1859763))) (node (node (lf 1243008891927830532) (lf 15435874311) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12685090995) (lf 138546787385398) (lf 12685090995) (lf 12685090995)) (node (lf 6241869851) (lf 1022425978204897318) (lf 6241869851) (lf 6241869851)) (node (lf 1139548160517701820) (lf 792724797103849492) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477261) (lf 1134993975837704220) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216607263) (lf 16643981408) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 140754334302278) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 7010609507207108591638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8117540257918819696672) (lf 1597587)) (node (lf 8412490009117514285188) (lf 119857371365406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893198019) (lf 124807857881100) (lf 13893198019) (lf 13893198019)) (node (lf 1941733) (lf 891809487940616204) (lf 1941733) (lf 1941733))) (node (node (lf 81604190059559036492267526) (lf 1026915281966759980) (lf 7674737351848366751806) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 125356003328046) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569875) (lf 1130507970409906202) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6936768483318561112078) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 113258758144078) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1022435874480783408) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227907) (lf 990893079265738772) (lf 3227907) (lf 3227907))) (node (node (lf 34636831121423) (lf 126450682740764) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624729795) (lf 981896875395989580) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 675618010907656204) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178801) (lf 7969714100451206758426) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3252619) (lf 7674674288259443916838) (lf 1368199)) (node (lf 2751782949) (lf 9150566932148176764958) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 846754801915494414) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248919785) (lf 972881979022753804) (lf 17248919785) (lf 17248919785))) (node (node (lf 7600842271574581174406) (lf 119855693643830) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 1144009971320225838) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839052823) (lf 1022420480244023328) (lf 5839052823) (lf 5839052823)) (node (lf 141303956299961) (lf 738672804676943892) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1269787) (lf 119855693693018) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 9298185936127558189114) (lf 103916399648939) (lf 103916399648939)) (node (lf 8523620443) (lf 855787289937690684) (lf 8523620443) (lf 8523620443)) (node (lf 3244301) (lf 990900775847247892) (lf 3244301) (lf 3244301))) (node (node (lf 88521357582479) (lf 16643981340) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 1135020364117311566) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 103358119706636) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 8117504225823265783834) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1153024870511509552) (lf 1384583)) (node (lf 15637749925) (lf 125355869110316) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 124805710135316) (lf 113813078204559) (lf 113813078204559)) (node (lf 958547) (lf 828740400520003598) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 17046683702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 1022418281489170468) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 140747823333396) (lf 1007707) (lf 1007707))) (node (node (lf 981886983952621706) (lf 1144039658604183652) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570745373) (lf 139651802185806) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523538463) (lf 1130524465500487742) (lf 8523538463) (lf 8523538463)) (node (lf 3162391) (lf 6789122477532624715798) (lf 3162391) (lf 3162391))) (node (node (lf 10625473221738958618640) (lf 1117010363385823260) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489772093574) (lf 9371972927815693402198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016101) (lf 891795194289242124) (lf 16712016101) (lf 16712016101)) (node (lf 3490125) (lf 7010555469509138186272) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 7895990176750040891422) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564335817) (lf 124804636262412) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 990879885126008844) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 10603446279) (lf 8117423179721670639676) (lf 11476885643)) (node (lf 26941055082509) (lf 1026916379263418414) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 1130507970141470742) (lf 14027432081) (lf 14027432081)) (node (lf 8121131109) (lf 6789122473134578204686) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442500260) (lf 1144039658134208566) (lf 103366442500260) (lf 103366442500260)) (node (lf 104576584816600607743361050) (lf 1022438072832983078) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358953151) (lf 882796790993436692) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 51129237020685) (lf 94564442800156) (lf 51129237020685) (lf 51129237020685)) (node (lf 140200551866527) (lf 136354743648356) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 1044959922079203408) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 7674701301061115166742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3309929) (lf 1153049058693939232) (lf 172037)) (node (lf 88859811084653856798556166) (lf 136350046027806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 138003473989644) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 140749299908620) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723245044522893318) (lf 837765197128482862) (lf 1153035866567475262) (lf 81605370723245044522893318)) (node (lf 1062952877965025450) (lf 139649654702126) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14832836805) (lf 1130517866014703642) (lf 14832836805) (lf 14832836805)) (node (lf 17114783975) (lf 7010609502809062080526) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 1135020364721520718) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 927843784262795322) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 140752723509296) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 972880879511109652) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 918836583665713180) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 1135019264605683788) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 828740400519954444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 8117315074638915878938) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3449251) (lf 7010609516003201613862) (lf 204807)) (node (lf 3288670245) (lf 783720899605282860) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 1022425976594284558) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906513073) (lf 936857579513495564) (lf 15906513073) (lf 15906513073))) (node (node (lf 2214731791) (lf 126452763508790) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 102261024309302) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 1022425977802244128) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 846759197344448532) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738740763) (lf 1035947770123173978) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510272543) (lf 1130512370738184252) (lf 6510272543) (lf 6510272543)) (node (lf 3162383) (lf 1044953867785797652) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 1026932871938015260) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217821732469624815622) (lf 981902372954128470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 114354578161676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3539327) (lf 1153025970023153712) (lf 1384581)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 114363102445710) (lf 124807186710548) (lf 114363102445710) (lf 114363102445710)) (node (lf 811091) (lf 990869989521260558) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 113256140750902) (lf 11879702697) (lf 11879702697)) (node (lf 12691900403601495359512) (lf 1022425978070679588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056411) (lf 828750296124751892) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236557) (lf 1144040758250029158) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980091053) (lf 126458199326806) (lf 16980091053) (lf 16980091053)) (node (lf 12913288354633530064926) (lf 1022425980218163268) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3293463) (lf 7969714098252183502870) (lf 3293463) (lf 3293463))) (node (node (lf 88521290481808) (lf 1144034160575987740) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 1144034160576036954) (lf 5436416071) (lf 5436416071)) (node (lf 16712016073) (lf 747682203089190924) (lf 16712016073) (lf 16712016073)) (node (lf 3342673) (lf 1153018272367902752) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 1153022670414479392) (lf 155653)) (node (lf 10805772432) (lf 139646433230876) (lf 10805772432) (lf 10805772432)) (node (lf 7047028805) (lf 1144039658134208608) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 972862187813158924) (lf 892971) (lf 892971))) (node (node (lf 1384601) (lf 1105948) (lf 8560262124484747264048) (lf 1384601)) (node (lf 11611234467) (lf 963864884700430380) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292552) (lf 124808529051668) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023651) (lf 6936651389728249266190) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1089632) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1035945568885194806) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 1022413883576811558) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 972865486348091412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51129237069845) (lf 927828389891653660) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705591) (lf 125358956118106) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 140752723673156) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 7674593214670058078230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3424613) (lf 7969885240535582031904) (lf 1138823)) (node (lf 125905424130211) (lf 7600896314765679738910) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107537483) (lf 124806381305868) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 792724797103849484) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 783720902088310828) (lf 1153030368875036732) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 8043618181331607306286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1794259) (lf 1022438071759241238) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 8117288046444081840142) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 846773493613166640) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304359002361) (lf 828759092217905172) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18144022454295) (lf 927837185984806940) (lf 18144022454295) (lf 18144022454295)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280644) (lf 140754334449752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3539307) (lf 1153024869706203172) (lf 1105927)) (node (lf 127005338427555) (lf 927828391100006430) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458639373) (lf 1022399588314824718) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 936852081955274764) (lf 15906480301) (lf 15906480301))) (node (node (lf 96217938911371) (lf 1035923580867362862) (lf 1153035867104346182) (lf 96217938911371)) (node (lf 26941189316623) (lf 9371873826633658515502) (lf 26941189316623) (lf 26941189316623)) (node (lf 14765719748) (lf 1044959918455324698) (lf 14765719748) (lf 14765719748)) (node (lf 66527500640313) (lf 8117423154432903200782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 981886979791339578) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1130507972423172152) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 936853181466918932) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 13690830876) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490495683) (lf 9298122896727891165262) (lf 13490495683) (lf 13490495683)) (node (lf 128108608413863) (lf 82464848642060) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 7010609509406131847194) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335897) (lf 3391869) (lf 7969849215037097885734) (lf 335897)) (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1044959917650018318) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753327947984) (lf 990910671452045324) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 5435957261) (lf 12483354682) (lf 5435957261) (lf 5435957261)) (node (lf 855780697969082510) (lf 14362001462) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1108004270019068102) (lf 1022438072430329888) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058410315186360) (lf 747682203089190932) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120407194820747) (lf 126452763508832) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 117661569302606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571287) (lf 1044959920737026108) (lf 8523571287) (lf 8523571287)) (node (lf 3326223) (lf 7010456384819777716246) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187406) (lf 1026933971449659420) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393151171) (lf 9371927891819419615318) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 720658405899026444) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162439) (lf 6789149504627947126816) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3440987) (lf 7969840204539308245024) (lf 286727)) (node (lf 11476967587) (lf 1144039658134208540) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1144052852273938528) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 792721498568917004) (lf 614443) (lf 614443))) (node (node (lf 1138699) (lf 6442680327) (lf 1153024871048380472) (lf 1138699)) (node (lf 12550791339) (lf 1135001672419639340) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502259728) (lf 127558583386132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056403) (lf 1153003977508569102) (lf 2056403) (lf 2056403))) (node (node (lf 945853788618670227) (lf 15301640199) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466515) (lf 1144034160575987766) (lf 1466515) (lf 1466515)) (node (lf 16711884953) (lf 1022421580158320678) (lf 16711884953) (lf 16711884953)) (node (lf 141304224522429) (lf 828752495148040212) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888187405) (lf 1026907583170199580) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638307647519) (lf 139652607492186) (lf 34638307647519) (lf 34638307647519)) (node (lf 12986944727638820388896) (lf 1022438074980466758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 7674674279463350894614) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3424615) (lf 8117504229121800667168) (lf 1335435)) (node (lf 11611218085) (lf 112160789856286) (lf 11611218085) (lf 11611218085)) (node (lf 13758980291) (lf 124807320944652) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 990883183660941324) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136398098436) (lf 11543830572) (lf 1153040264479834172) (lf 81000834017453136398098436)) (node (lf 103915728511141) (lf 117659421818926) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 1130491477735243802) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 7305658328797149446158) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191877664902) (lf 963883579015348302) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855654) (lf 125356808634426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020317460381850) (lf 1022424879364341808) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885304) (lf 990888681219162132) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 18144022421519) (lf 117653515976732) (lf 18144022421519) (lf 18144022421519)) (node (lf 4765294659) (lf 927853679867445324) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 140753059471464) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 6936696432321592819738) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3391859) (lf 8117360117232259432486) (lf 581639)) (node (lf 1035923583082487942) (lf 8486466131094915432478) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301387) (lf 1022408384407977998) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 140750105313292) (lf 8523735119) (lf 8523735119))) (node (node (lf 6420178585566483398790) (lf 113258623778870) (lf 1153042465382170712) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 1026916379263762478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973401623) (lf 1022413883174158368) (lf 5973401623) (lf 5973401623)) (node (lf 13872496543862660726840) (lf 8117504219226196017166) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563942553) (lf 1135024762768031830) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 1026922976333529146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 1044959920468590648) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326217) (lf 140750239547412) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615255) (lf 786460) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369576645) (lf 9298140911126400680014) (lf 15369576645) (lf 15369576645)) (node (lf 1108012517094375590) (lf 91262015406092) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391803) (lf 7969849208440028119066) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1106053) (lf 3506557) (lf 8560118009296671146032) (lf 1106053)) (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 124804904730644) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753059315888) (lf 675618010907705358) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10805715087) (lf 981886982274367546) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365801) (lf 15435874358) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108004270018969750) (lf 140754333990944) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056315) (lf 936833390257324052) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 139646433230853) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 126457662455886) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523571231) (lf 1022424880303865918) (lf 8523571231) (lf 8523571231)) (node (lf 3277077) (lf 6051252714582900473878) (lf 3277077) (lf 3277077))) (node (node (lf 53328528793629) (lf 1144027563506122780) (lf 53328528793629) (lf 53328528793629)) (node (lf 7896134315035445444742) (lf 1144031961552781398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257833) (lf 828744798566531084) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 1153012774809681952) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 7231979448788838760480) (lf 548875)) (node (lf 12013887651) (lf 94568603549726) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 17181925475) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 891800691847462924) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 136347495137287) (lf 1153025970560024632) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 963865983540707374) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448521) (lf 1022408384944848918) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 8117261024846317568014) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 12416606373) (lf 139646433230902) (lf 12416606373) (lf 12416606373)) (node (lf 6107586635) (lf 1022431475763118118) (lf 6107586635) (lf 6107586635)) (node (lf 2089087) (lf 828753594659684372) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521677) (lf 1144001175226662940) (lf 51129505521677) (lf 51129505521677)) (node (lf 96114251522628260181950494) (lf 16912449632) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 811043) (lf 1022435876628267088) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 7305757412386998288406) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3211625) (lf 8560262115688654241824) (lf 1597603)) (node (lf 1368103) (lf 10603986974) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 124808529051660) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 936845484885409804) (lf 2072813) (lf 2072813))) (node (node (lf 81605370651179753903570950) (lf 1144008872278605868) (lf 7969885257028256448574) (lf 81605370651179753903570950)) (node (lf 846773498580123812) (lf 126455514972206) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832836819) (lf 1022424877887946778) (lf 14832836819) (lf 14832836819)) (node (lf 17114800375) (lf 7969786151448175050766) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410071) (lf 1026933973798649934) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 1130524464560963632) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260675) (lf 855787287454646292) (lf 3260675) (lf 3260675))) (node (node (lf 2214846479) (lf 138546787041308) (lf 2214846479) (lf 2214846479)) (node (lf 14161600707) (lf 9298140910026889052236) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 720654007852449804) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211569) (lf 8117288053041151606810) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3375481) (lf 8117396146029278461990) (lf 1630343)) (node (lf 3288670247) (lf 9371927861033094037534) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 1022421578547707918) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906709713) (lf 990896377800671244) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574514024582) (lf 119855827861558) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 9298194936729743179822) (lf 97318524510351) (lf 97318524510351)) (node (lf 7986667543) (lf 1022421579755667488) (lf 7986667543) (lf 7986667543)) (node (lf 136905775456473) (lf 747680004065902612) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437673631771) (lf 1026940570734198874) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648923) (lf 117661435084876) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305311) (lf 882808887701962812) (lf 6510305311) (lf 6510305311)) (node (lf 3260685) (lf 972891874627551252) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282391) (lf 16912449564) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687948871) (lf 1144027563506270286) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 104457765552140) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 8117540254620284813338) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646727) (lf 3408255) (lf 7674701315354766327856) (lf 1646727)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 114363102478534) (lf 124806381305876) (lf 114363102478534) (lf 114363102478534)) (node (lf 958515) (lf 846754799297921038) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 13691297868) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842846736) (lf 112156629106742) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 66526963769431) (lf 846766896543399972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 738678302235164692) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 1144039658738401380) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107373) (lf 119861129461846) (lf 12685107373) (lf 12685107373)) (node (lf 8523472927) (lf 1044959920871243838) (lf 8523472927) (lf 8523472927)) (node (lf 3211543) (lf 6936696430122569564182) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 1135024762163740700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 9372081014206750490710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 972859988789870604) (lf 15638241481) (lf 15638241481)) (node (lf 3178833) (lf 7674638256163890004000) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8117423164328507850784) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 10603642910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 124804904730636) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 1044923081459761164) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 10604306462) (lf 8560145037491505184828) (lf 13624369291)) (node (lf 33538393350157) (lf 1135002771930923054) (lf 33538393350157) (lf 33538393350157)) (node (lf 941365585509941392) (lf 1022424877619511318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566565) (lf 6936696425724523053070) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 16912539772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12617973938) (lf 1144040757645852726) (lf 12617973938) (lf 12617973938)) (node (lf 121510733439179) (lf 1044959919260631078) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754603163894) (lf 936839987327189012) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 51131384569877) (lf 1035922479140667420) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551768223) (lf 138553766936676) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 140752723771472) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 7969849206241004863510) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3359083) (lf 6789149506826970382372) (lf 303109)) (node (lf 88859811120682653817520134) (lf 138549069316126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 127558583386124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 846777889042399244) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 11678031918) (lf 8117540274411494113342) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 7896134300734210031662) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120960776290500) (lf 1022435873004388378) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114783959) (lf 1153024868229808142) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 9371873833230728282170) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057741) (lf 140749300523056) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 990895278289027092) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 927843783054671900) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1144026463994642508) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 855761998686830604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 7010555466210603302938) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204805) (lf 3473785) (lf 8117414160427787976742) (lf 204805)) (node (lf 3825541157) (lf 11543167020) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472298815690) (lf 1022431474152505358) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17248886993) (lf 972886377069330444) (lf 17248886993) (lf 17248886993))) (node (node (lf 3288473615) (lf 139647037456438) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 1035930175722176566) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441649815) (lf 1022431475360464928) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185273) (lf 891795194289242132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590831888008332066826) (lf 1117012563281772634) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 126457528238156) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523620431) (lf 936852083230507068) (lf 8523620431) (lf 8523620431)) (node (lf 3211535) (lf 140751984590868) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 1144026463994478620) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768226848774) (lf 8412697199984778100822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 118753161543692) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178821) (lf 6493992592248802672672) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 9060139036) (lf 1153029268558086192) (lf 1646725)) (node (lf 3154485291) (lf 8043699245025388494892) (lf 3154485291) (lf 3154485291)) (node (lf 113813011087502) (lf 124807320944660) (lf 113813011087502) (lf 113813011087502)) (node (lf 811059) (lf 140747017977870) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 14362386518) (lf 1543675923) (lf 1543675923)) (node (lf 11879702673) (lf 1135020364117164086) (lf 11879702673) (lf 11879702673)) (node (lf 103972048137830297584074776) (lf 1022435873675477028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 846764694902669332) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477275) (lf 1144052852877934716) (lf 33537319477275) (lf 33537319477275)) (node (lf 138551150198956) (lf 136353804124246) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321753) (lf 1022431477776384068) (lf 6510321753) (lf 6510321753)) (node (lf 3326231) (lf 8117288050842128351254) (lf 3326231) (lf 3326231))) (node (node (lf 88521290481808) (lf 125351037239324) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286983) (lf 9298185953719744233562) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 828746997589819404) (lf 16712016041) (lf 16712016041)) (node (lf 3178841) (lf 6936804522011184791584) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 7010609512704666730528) (lf 548869)) (node (lf 1335331) (lf 1035953265466703900) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 1135033558256894048) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 990876586591076364) (lf 909411) (lf 909411))) (node (node (lf 1646745) (lf 113258757996572) (lf 1153040263674527792) (lf 1646745)) (node (lf 12550774955) (lf 9371909854331165917228) (lf 12550774955) (lf 12550774955)) (node (lf 101553310987325458780586000) (lf 124809065988116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7010438366023221690382) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 786439) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 119853210615862) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 1022418281623388198) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050138345532) (lf 990879885126008852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33537051025421) (lf 963857187447488540) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576082975) (lf 126458467762266) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510223393) (lf 140754334285892) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 8117315072439892623382) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3457381) (lf 8117459193125526880288) (lf 1204359)) (node (lf 11611185315) (lf 8043618172535514284062) (lf 11611185315) (lf 11611185315)) (node (lf 5167996939) (lf 124806918242316) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 828753594659684364) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 94566925910060) (lf 7969930291925018607676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 837765194645454894) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1044959918186889238) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8560009904213916385294) (lf 8121147447) (lf 8121147447))) (node (node (lf 711652314142883974) (lf 112159246516300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241050) (lf 1022420481317765168) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249067261) (lf 846773490995822612) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454287) (lf 1116988373152940060) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650795946142) (lf 138555109113976) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076773038304280612) (lf 1044959922884509788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 1153030366324899862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3285391) (lf 6789194543922755797030) (lf 122887)) (node (lf 783718705347707014) (lf 9371873817837565493278) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939109294114947140) (lf 1022401787338113038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 972880879511109644) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124955787) (lf 102263507337270) (lf 8117540284307098763344) (lf 113810124955787)) (node (lf 61026184060967) (lf 8043744282121173909550) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 140754333941786) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 1153025967741452302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 1035945570965700694) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9150566947541339553850) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1022424879901212728) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 972881979022753812) (lf 3227913) (lf 3227913))) (node (node (lf 2080563215) (lf 13825064988) (lf 2080563215) (lf 2080563215)) (node (lf 13758931139) (lf 9371909873022863589454) (lf 13758931139) (lf 13758931139)) (node (lf 1108013067185963206) (lf 84664140333068) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3277113) (lf 8117414153830718210074) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598041) (lf 3416479) (lf 8117423167627042734118) (lf 598041)) (node (lf 11342766245) (lf 837764095133827116) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 140752723230734) (lf 5436465167) (lf 5436465167)) (node (lf 140753327947952) (lf 1044953867785797644) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 3288604689) (lf 927843786745823290) (lf 3288604689) (lf 3288604689)) (node (lf 855780697969049742) (lf 14630469686) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 972895731106496662) (lf 1130524463487221792) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153058410315055288) (lf 828746997589819412) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073901723) (lf 126452897726560) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 119860592590926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107619359) (lf 1130531062436134972) (lf 6107619359) (lf 6107619359)) (node (lf 3178773) (lf 7305604289999667413014) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802154638) (lf 1035941170838618140) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 127007486173379) (lf 1026938369496318038) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659625) (lf 738672804676943884) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211591) (lf 6936723457217891975200) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3473755) (lf 8117414157129253093408) (lf 548871)) (node (lf 12013838499) (lf 1117019159478976540) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 9372081021903331885156) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 828750296124751884) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 125351036682247) (lf 7674701319752812838968) (lf 1006739467)) (node (lf 11745452171) (lf 1144008871808598060) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632368042000) (lf 17181728788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056371) (lf 5903651735997144842254) (lf 2056371) (lf 2056371))) (node (node (lf 10182728842672787832836) (lf 15301927012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 125351037239350) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962432152) (lf 1130507971215212582) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606910172) (lf 846766893925957652) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537319477269) (lf 1035914782559158300) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 15301640288) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 1044959921408114758) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 8117396137233185439766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8560226086891635212320) (lf 1597579)) (node (lf 15369314469) (lf 113260301500446) (lf 15369314469) (lf 15369314469)) (node (lf 14698520779) (lf 138001460477964) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 846773490995822604) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 981879285692973100) (lf 1153042463503122492) (lf 1171471)) (node (lf 130304007577765) (lf 119858445107246) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1022408385213284378) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 8117315068041846112270) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 981897977390645326) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 126456320278586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1022425978875985968) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 140749299908628) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 119852807667740) (lf 34636831121431) (lf 34636831121431)) (node (lf 13356277955) (lf 8043744298613848326220) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 140754334580840) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457327) (lf 7010483408616565243930) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3424627) (lf 8560081975002093977638) (lf 1171591)) (node (lf 1035923583015338118) (lf 9371909846634584522782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 1022413881966198798) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 882809985133166604) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600770206283894702214) (lf 113258757996598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 1035923578652721198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1022418281220735008) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 1153035863346249742) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139161) (lf 1135024762902249558) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 1135009369001033786) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510305367) (lf 140752723574840) (lf 6510305367) (lf 6510305367)) (node (lf 3178765) (lf 140750642249748) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 15301640220) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369609413) (lf 9371927887421373104206) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 96760244633612) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 8117423161029972967450) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187975) (lf 3539325) (lf 1153022671488221232) (lf 1187975)) (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 124805307432980) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 720654007852498958) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 102263507648570) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365777) (lf 16643981366) (lf 26941189365777) (lf 26941189365777)) (node (lf 1108003719927611542) (lf 1022408385884373028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 972862187813158932) (lf 1024123) (lf 1024123))) (node (node (lf 981871590588432522) (lf 139647037456480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860077) (lf 136353267253326) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523538511) (lf 1022431477373730878) (lf 8523538511) (lf 8523538511)) (node (lf 3293461) (lf 6125039690877872898070) (lf 3293461) (lf 3293461))) (node (node (lf 53328528793625) (lf 981902372551442460) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486430125394151096454) (lf 8486529212276024311894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 846759197344448524) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 6789194540624220913696) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 7305766425083811184672) (lf 286739)) (node (lf 8338730055520019054755) (lf 95668115193886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 124804099325964) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 936836688792256524) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 136348502523932) (lf 7305766440476973973564) (lf 11476787339)) (node (lf 1417261) (lf 981880382318624814) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 1022418280549646358) (lf 14027448465) (lf 14027448465)) (node (lf 1126035161941164210) (lf 6125039686479826386958) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47832447049751) (lf 16644087928) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685041829) (lf 1035953265466703926) (lf 12685041829) (lf 12685041829)) (node (lf 6107586587) (lf 1130517866820010022) (lf 6107586587) (lf 6107586587)) (node (lf 8523735103) (lf 846767993437601812) (lf 8523735103) (lf 8523735103))) (node (node (lf 51131384602653) (lf 94561624227868) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911243935) (lf 17046683744) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876195) (lf 1130522267685158992) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 7969840199041750106134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 1153040262600785952) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 125354929586206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 124809065988108) (lf 13893197963) (lf 13893197963)) (node (lf 1941709) (lf 972874282441244684) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723237347941498886) (lf 95666437537838) (lf 7969930293024530235454) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 136351119769646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564352197) (lf 1022425977399590938) (lf 14564352197) (lf 14564352197)) (node (lf 16712130791) (lf 8117360104038119899150) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893719) (lf 1117005966212005966) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423445192728) (lf 918836585008037946) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 68725718605901) (lf 1044959919931719728) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293443) (lf 882808885621522452) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 139646432886812) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 9371927886321861476428) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 747675606019325964) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1153009475872096282) (lf 3244337) (lf 3244337)))) (node (node (node (lf 57349) (lf 3408249) (lf 8560118003799113007142) (lf 57349)) (node (lf 3825541159) (lf 1144001175227203614) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629957) (lf 1130507969604599822) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919761) (lf 1044939574134423564) (lf 17248919761) (lf 17248919761))) (node (node (lf 1187857) (lf 8926265398) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 12482723894) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748167) (lf 1130507970812559392) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456441) (lf 792716001010696212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029859676187) (lf 1026940570868416602) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 119860458373196) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510272591) (lf 1022424880169648188) (lf 6510272591) (lf 6510272591)) (node (lf 3293453) (lf 990906273405468692) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282383) (lf 17046683676) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 9372062995410194464846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 107756703088652) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244351) (lf 1153040262198132762) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1187973) (lf 3441023) (lf 7969849220534656024624) (lf 1187973)) (node (lf 15637815465) (lf 136350985551916) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 124806918242324) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974947) (lf 855761998686879758) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 13691314252) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227708629008) (lf 963883575726948406) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 66526963769417) (lf 1022420480512458788) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 747685501624123412) (lf 2072827) (lf 2072827))) (node (node (lf 8043618172539877081226) (lf 1135033558861054054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 14362083414) (lf 16980091067) (lf 16980091067)) (node (lf 12913153246644708950046) (lf 140752723623998) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3227927) (lf 7010483406417541988374) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 1144031961552699420) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646665) (lf 1026940568519573594) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 990874387567788044) (lf 15638241449) (lf 15638241449)) (node (lf 3244369) (lf 7969786161343779700768) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8560145022098342395936) (lf 1204357)) (node (lf 10773348921001831055364) (lf 963857187447685150) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 124805307432972) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 140748226035724) (lf 2056363) (lf 2056363))) (node (node (lf 909820593553129611) (lf 927828393717252126) (lf 1153025970828460092) (lf 909820593553129611)) (node (lf 33538124849165) (lf 1144009971319881774) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1022425977131155478) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7010483402019495477262) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279848181766) (lf 17046683653) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12349489316) (lf 1135043453861691446) (lf 12349489316) (lf 12349489316)) (node (lf 121510733439131) (lf 140752723427366) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118619838) (lf 990883183660941332) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 51131384569869) (lf 1116987273641295900) (lf 51131384569869) (lf 51131384569869)) (node (lf 105015844126878) (lf 139653278580836) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 140754334384208) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 8117423158830949711894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3391851) (lf 7010510435711887654948) (lf 565253)) (node (lf 96218610196643) (lf 139648580960286) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 17181728780) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 990893079265738764) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938927759) (lf 11678048302) (lf 1153040264614051902) (lf 96217938927759)) (node (lf 1062952877965025444) (lf 8043708253324154880046) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14765719762) (lf 1130522264061280282) (lf 14765719762) (lf 14765719762)) (node (lf 16577781975) (lf 7305766415188206534670) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 981902375437156438) (lf 3825475609) (lf 3825475609)) (node (lf 136351858360472) (lf 8043744288718243676218) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332555702301) (lf 140754334122032) (lf 53332555702301) (lf 53332555702301)) (node (lf 3547567) (lf 1044938474622779412) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 981886979388424220) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953832472922519257092) (lf 8043744299713359953998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 936826793187459084) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 8117360110635189665818) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3187075) (lf 1153024869840420902) (lf 204817)) (node (lf 7046766629) (lf 918828887084285996) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097464516) (lf 1130517865209397262) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248886961) (lf 990900775847247884) (lf 17248886961) (lf 17248886961))) (node (node (lf 5435957263) (lf 12482723845) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 1116994970222805046) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1130517866417356832) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 972859988789870612) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008776339) (lf 1135026961925505114) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510207007) (lf 972880880249536572) (lf 6510207007) (lf 6510207007)) (node (lf 3244303) (lf 140752253059092) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 963883575726948380) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821735768159698950) (lf 8486484176279750525014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 120952453234700) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 6936714450018637217824) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 102263507337244) (lf 1153030368069730352) (lf 1253521)) (node (lf 3959791659) (lf 918828888426643500) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 138001460477972) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 5682272792713718054926) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 11879686313) (lf 1144027563506122806) (lf 11879686313) (lf 11879686313)) (node (lf 12691900407449987383320) (lf 1044959919126413348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072701) (lf 855771894291628052) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521691) (lf 774706000279355420) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 1022435875822960708) (lf 6510321745) (lf 6510321745)) (node (lf 3162395) (lf 1153009475603660822) (lf 3162395) (lf 3162395))) (node (node (lf 10805821592) (lf 126450683084828) (lf 10805821592) (lf 10805821592)) (node (lf 7047028807) (lf 9371972930014716657754) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 846761396367736844) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211609) (lf 7010591498306157215776) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 7231970441589584003104) (lf 90119)) (node (lf 2617548835) (lf 1117018059967332380) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1144040757645852768) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 140747823333388) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 117656804573212) (lf 1153042462697816112) (lf 1646761)) (node (lf 11611234443) (lf 981879283209945132) (lf 11611234443) (lf 11611234443)) (node (lf 12396576851988690042896) (lf 124809334456340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1106016) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 1026940568519524406) (lf 1532083) (lf 1532083)) (node (lf 136903762043033) (lf 846767996055027750) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852565098911132447113276) (lf 1044923081459761172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237069837) (lf 981871586225405980) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705583) (lf 136354072559706) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 1022431477910601798) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211553) (lf 1153012774138593302) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3359079) (lf 8560181050895361425440) (lf 1335431)) (node (lf 125905692565667) (lf 837756398552432670) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107553867) (lf 103360737280012) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 846767993437601804) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 837764097616855084) (lf 1153035866433257532) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 112161863598126) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 140754333909014) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 1026932874152804428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 119859250413626) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 1022421580829409328) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249067257) (lf 855780690384781332) (lf 17249067257) (lf 17249067257))) (node (node (lf 34636831121435) (lf 442396) (lf 34636831121435) (lf 34636831121435)) (node (lf 1144019321196232862) (lf 139654620758136) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076771388835266596) (lf 1130531064583618652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 1153042460952985622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3482023) (lf 6936768496512700645414) (lf 188423)) (node (lf 8486285992611741450374) (lf 8043744273325080887326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 1022405085873045518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 990895278289027084) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198697611) (lf 1089590) (lf 1153040265822011472) (lf 113811198697611)) (node (lf 34637904994319) (lf 981880382721572910) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106587207) (lf 1022407286104293408) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164280) (lf 8117459183229922230286) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 9298140900131284402234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 1130517868027969592) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 990896377800671252) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 14362001436) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 981897974907617358) (lf 15369543875) (lf 15369543875)) (node (lf 1108013067185963174) (lf 87963077869580) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3309881) (lf 1153024869035114522) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598057) (lf 3441021) (lf 1153025969352065062) (lf 598057)) (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 140754333843470) (lf 43435743043599) (lf 43435743043599)) (node (lf 129757943038128) (lf 140751984590860) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 5436088337) (lf 927843786880041018) (lf 5436088337) (lf 5436088337)) (node (lf 855780147877691534) (lf 786486) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108004270019068054) (lf 1044959918857977888) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121531562716496056) (lf 846761396367736852) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073868947) (lf 138547391594592) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 13825212494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523571279) (lf 140750105632828) (lf 8523571279) (lf 8523571279)) (node (lf 3195157) (lf 8117261029244364079126) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 1117005965339246620) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044291) (lf 1035945568885276758) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 747680004065902604) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 7010510433512864399392) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 8560136014899087638560) (lf 155659)) (node (lf 11476983971) (lf 1144050653250650140) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 124805710831654) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 846764694902669324) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 126450682527751) (lf 7969849224932702535736) (lf 1812045835)) (node (lf 12550758563) (lf 11677384750) (lf 12550758563) (lf 12550758563)) (node (lf 14027448525) (lf 17181925396) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 6125012664882062114830) (lf 1859795) (lf 1859795))) (node (node (lf 1243006692703223812) (lf 15436128358) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550824083) (lf 126450683084854) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 1022424878693253158) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 855774093314916372) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129505521685) (lf 1116979577059786780) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216672799) (lf 15435874400) (lf 69823216672799) (lf 69823216672799)) (node (lf 843875) (lf 140752723689542) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 1153022669743390742) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539303) (lf 1153035864554209312) (lf 1335443)) (node (lf 15369347237) (lf 117658348077086) (lf 15369347237) (lf 15369347237)) (node (lf 13758980235) (lf 124807723646988) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 855780690384781324) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603766799) (lf 94566926254124) (lf 1153049060572987452) (lf 25840603766799)) (node (lf 130304812916909) (lf 11677728814) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569923) (lf 846761398985261082) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 113258623926350) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 136351925076026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817037) (lf 1022431476434206768) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195139) (lf 846777889042399252) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 6442893340) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 963882476886474828) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 78066667864076) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522863) (lf 7674566195271317061658) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1153018272770555942) (lf 1237127)) (node (lf 1384489) (lf 981871586628550686) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1022418280012775438) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 936853181466918924) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 117656670355510) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 1135002771931267118) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151127) (lf 846764697520144416) (lf 5839151127) (lf 5839151127)) (node (lf 141303956299993) (lf 720658405899026452) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 972878685320454294) (lf 1144031962157006934) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105016045559963) (lf 1144016568389992506) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305359) (lf 140754334187576) (lf 6510305359) (lf 6510305359)) (node (lf 3195149) (lf 972886377069330452) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 15435874332) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 1026933971449806926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 101158828015628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 1153025968546758682) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253511) (lf 3359103) (lf 7010609521500759752752) (lf 1253511)) (node (lf 12416524453) (lf 11543511084) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 124805575901204) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 747675606019375118) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 102263641866298) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 16912449590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 1022413883442593828) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 990876586591076372) (lf 1040507) (lf 1040507))) (node (node (lf 981886983952621714) (lf 1035953267547095140) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 5839118367) (lf 1130517868430622782) (lf 5839118367) (lf 5839118367)) (node (lf 3326229) (lf 6493974572352735019030) (lf 3326229) (lf 3326229))) (node (node (lf 53328528777233) (lf 117654187327516) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 9298185951520720978006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 855766396733407244) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 6936768493214165762080) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 7674701306558673305632) (lf 548899)) (node (lf 1351717) (lf 7600842271570151194654) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 15233875980) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 972865486348091404) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 10604290078) (lf 7969849227131725791292) (lf 13624270987)) (node (lf 33538393350181) (lf 95663954509870) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432137) (lf 846759199962005526) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 6493974567954688507918) (lf 8389599349) (lf 8389599349))) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685090981) (lf 1135032458745249846) (lf 12685090981) (lf 12685090981)) (node (lf 50033349713947) (lf 1022435873809694758) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 855775192826560532) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 11543085084) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 126459138850916) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1130524466708447312) (lf 1892579) (lf 1892579)) (node (lf 3326245) (lf 1153024868766679062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 106501) (lf 3260777) (lf 1153042461624074272) (lf 106501)) (node (lf 88858040197222780681601030) (lf 126454441230366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 124809334456332) (lf 14698504387) (lf 14698504387)) (node (lf 1941677) (lf 990888681219162124) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590043142) (lf 95666571755566) (lf 8117504245614475083838) (lf 81605370723245044590043142)) (node (lf 1062946280693907620) (lf 138550143057966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832787653) (lf 1022431474957811738) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1153018271159943182) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 1117005966346223694) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058262794264) (lf 8043708259921224646714) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 51133398229021) (lf 140749300326448) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 936852081955274772) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 12482723868) (lf 17044242358287) (lf 17044242358287)) (node (lf 8338874188302428700867) (lf 1026932871938179148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 792711602964119564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 7010510430214329516058) (lf 3260721) (lf 3260721)))) (node (node (node (lf 139271) (lf 3424633) (lf 1153022670817132582) (lf 139271)) (node (lf 7046766631) (lf 95669054717996) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 1022424877082640398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919729) (lf 140750239547404) (lf 17248919729) (lf 17248919729))) (node (node (lf 1140973581) (lf 9060483126) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 981886979388424246) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 1022424878290599968) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 828744798566531092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 1035947769988956250) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 13690994764) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523620439) (lf 891816086956720188) (lf 8523620439) (lf 8523620439)) (node (lf 3326221) (lf 990910671452045332) (lf 3326221) (lf 3326221))) (node (node (lf 87421577519247) (lf 112156629106716) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 9372081009808703979598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 108856348934156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 1153042461221421082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3473791) (lf 8117423173124600873008) (lf 1253509)) (node (lf 15637881001) (lf 138550008840236) (lf 15637881001) (lf 15637881001)) (node (lf 114363102478478) (lf 103360737280020) (lf 114363102478478) (lf 114363102478478)) (node (lf 974899) (lf 972855590743343118) (lf 974899) (lf 974899))) (node (node (lf 936845490254913678) (lf 13825515598) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 11879702701) (lf 981897974504865846) (lf 11879702701) (lf 11879702701)) (node (lf 12691792317210438467608) (lf 1022424878559035428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 792721498568917012) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 1135033558995271782) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021037) (lf 125358687682646) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913288357932064948254) (lf 140754334236734) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3277079) (lf 7305631311597431685142) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 119853210615836) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899528773) (lf 1135026961187078234) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 720660604922314764) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260753) (lf 8560081971703559094304) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1153025968949411872) (lf 1335429)) (node (lf 10773348923201055662084) (lf 86867861487646) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1663051) (lf 124805575901196) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 828752495148040204) (lf 1663147) (lf 1663147))) (node (node (lf 42333143965709) (lf 963857190602063902) (lf 1153029269363392572) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 102266258800686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 1130517865746268182) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 87421443301523) (lf 17046741118) (lf 87421443301523) (lf 87421443301523)) (node (lf 12617924772) (lf 1144050653250650166) (lf 12617924772) (lf 12617924772)) (node (lf 121510733373595) (lf 140754334040102) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754603163838) (lf 1044926379994693652) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 85837127663781805736280076) (lf 1135001672419213340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139650796044462) (lf 136354877866086) (lf 139650796044462) (lf 139650796044462)) (node (lf 64328477483077) (lf 1044959922616074328) (lf 64328477483077) (lf 64328477483077)) (node (lf 3260711) (lf 1153025968278323222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1351813) (lf 3457387) (lf 1153018272636338212) (lf 1351813)) (node (lf 127004935774371) (lf 7896134291938117009438) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388872717) (lf 17181925388) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 855787287454646284) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124972175) (lf 963865986829303854) (lf 1153042463637340222) (lf 113810124972175)) (node (lf 1433647) (lf 927837187193028654) (lf 1433647) (lf 1433647)) (node (lf 14497235140) (lf 1022438072027676698) (lf 14497235140) (lf 14497235140)) (node (lf 1144050661371723990) (lf 7674701296663068655630) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5972959257) (lf 117656670437462) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 963872581281824826) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 846777891659677752) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 140750105313300) (lf 3383707) (lf 3383707))) (node (node (lf 2080595983) (lf 102261024309276) (lf 2080595983) (lf 2080595983)) (node (lf 97926681079912863791333380) (lf 963883576398102606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 972855590743293964) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 1153018271965249562) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3219847) (lf 7231979452087373643814) (lf 335889)) (node (lf 3825606697) (lf 981879282806997036) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1022438071222370318) (lf 1695823) (lf 1695823)) (node (lf 15638077617) (lf 972891874627551244) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214731789) (lf 12483338298) (lf 2214731789) (lf 2214731789)) (node (lf 855780697969082534) (lf 1144016568389681206) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 118211661586583) (lf 1022435873407041568) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 990874387567788052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820755) (lf 125353251864672) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029098) (lf 138552156323916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523620383) (lf 990895278759051324) (lf 8523620383) (lf 8523620383)) (node (lf 3260687) (lf 5903651740395191353366) (lf 3260687) (lf 3260687))) (node (node (lf 720663361889681550) (lf 981897974504865820) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 118211393167559) (lf 9150566962934502342742) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757233557544) (lf 127550328307724) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227973) (lf 7010501426313609642016) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 102263641554972) (lf 7969930285327948841008) (lf 1384593)) (node (lf 3959808043) (lf 9150503889449974857772) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 124807723646996) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395718072385586) (lf 5903633721598635327502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 981902372551442486) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 140752723410980) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 891800691847462932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 837756396002066460) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 139652339056726) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321697) (lf 1022438074846249028) (lf 6510321697) (lf 6510321697)) (node (lf 3244315) (lf 7010510428015306260502) (lf 3244315) (lf 3244315))) (node (node (lf 10805821584) (lf 136347495694364) (lf 10805821584) (lf 10805821584)) (node (lf 5436416069) (lf 9372063002007264231514) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 855768595756695564) (lf 909421) (lf 909421)) (node (lf 3227993) (lf 7969822190140798730272) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p37036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c49949558d02177c37186e523a225548a18bdb23ae1a0437286f90a022fd42b18be4a3af16146ce4bdb8bf217ec5ed890ca3a7011c3b9811897b71be4280855712bf15445ed490d921a257a8a1c6810bbe258628586e492ab474437b8b9c92a725544a9808892bf257c4b080888f7708d437b86fb073e1eea5e7d1110e851eee1258d0c8e8f437c3dd45df8bbe179c2fc91d10e8e2f3c69e865f0f1e0cec18b8d0104a2347c89282fb22112f3e12c83171a01243637c86f7092a2f3c601856717e91d1e2ef86df0e8e2432609c149181b03cc101490d8cd2243437c868b097e2fee227854a962f13f4493c06922862002486c68b09791d1e8e885df0cbe1e3c36f8da31b3a304c2fc8b1706d2186c3608c3f124e1d1c22d852d121925ce4b98744972f101409f858909fa12345acc7ff12e721443fa490d8dbe179c2fc82770b9a1bac4868b9712e621c4430870523a60cec17f808892e71bdc5ce86a70c8a1be45c1868b0d02209c2dc83d10ac6138c5bb474781c600dc20286f9079e0eb46c8804b191e04ec0348747108a200427e84f90a9a2e0a493cc3f1b3a186c22c8d85087e2d623c7cd9d0c36010422c8d85187e10fc49345df8d021b0433286630dc209cc07a8419029a36b44b98295055630fc680803704ba2fec2ef883310be1e3c10f4bfb87fa100c6c88d8500a6010404449738df60dea3c8c8510f2125c64b8897301112fbe077808896a305340444b178df22fec37d8b511412055c66286f917f61bec37b8c0d0d161a040b78b1703b2158c5f781718a02139a0b7c171005205ba58bcd770df62d4437b8c0d07062c5a8eac5671785474e5cd862d14e1474634486810be21b8c18b85b0a39f09f41b68346a39b0bdc17151cb89520ecc1f551c984b208628dbc6f9236e14928e3c3b3075a12ea8bcc6f722f1471637c85450e19470e0788200a19b128c86651c1829a09cc07a8088a20b1bcc0ab853722091f4e3ec87d2a37f1efc8dec8471059453e306914f0f9d45363798383229946ee181869490df21bc3e487178dde1c5c33b8342a37343fc43051b78d0a1c828dad1630c410f4e2c783d2a36703b406651b18a7a18bc05090faa35f123c23a51ad882e0222294c42d0946150c294477d90ba1df28d5c78b2353450c03447c390a21f0a8d3c41d01111f1e40d87c6a34b1bec1cb871e8e7f1cfc3d251a3907e18328d0c637233f10cc310516f8d761c6a431c6fb0d260c34187916f0a551ce639c8862a33b1cfc4308700a3370a2c31051998df60a2c1cb87210d0e0d9a8cbc429232b032423b51938942139a8c8c6930979463e4388806a31b1bec148816906c92076040808503f51cee39d881ca31704040965189894a129c01a51878df60e64390518584ea0c027bfc115071608d47bf44eb8df6059486c44e589d61a1427251838c9a1bbc355838d0e2d460621a8431006945fe37786ff0f5e45f637786a70c8a1c5a2dec58f0b7945ee2cb83e90d7a172a8bcc3970e3920f62cb859b048d20ee39f883b0c191eae30682cb107a21943d551778e0e45d6306886110e220ea407c73b101d20264328808a2e710e48b751718136059c8b7c437006945b6217842b006945ae018816ca2d31a548b3c09b076a042401a5165905621d28b1c5990b3600d28b0c8690fdf211c3f7515f8c86449a8aec6ef0e2d456e2ca86390b61456680f8f4b0316395a8abc0c905160e54171515585160b8a8a9c5950c7a449a3d7d14710dd1cf639e87ae90572164415515184fe0b2a86bd0d70c190f4e1e985bca29f211c41f514d860a0d0a8a5c27f060a0d2a8a4c807228f21c443047ad908e1eb28a2c7ad108e21da8a1c8450e8d45061d683eca27f03c4101513d80a2099c16a8244a2771d9c89cc85f0f0d44de2548524a067037c0f85023860e0d7a810c03f0502082c2f88230a0031a1c34984e29fef408481183f920513fb68008fed04c63fda800c25f04c24002816d02d2066101c814502d88121014816502187f6101481051358b86104488d51338b2e1882898c209046144be02983b108520faa896c5950b320f3a895d01507fa4072894c26704ca0ad2893c6fb050a18827ecc25304b23f6288dc0512235449602882690111448e12f8334a2430a04321911f885a1882889d11305dd4476040807f00da446e124803307dd446602984110111445e2cb86f70d721a5288ac6430569444e3d9911190be1e3a885c05122154436132910ca21f0524100510d80a20824124510b8492007c044510980a2099c12551078026001c000806907aa1d043f1c85d0fc544161a4867d0a31440e20d8088a1d343a438388610e7e1f2442483430c1219fa874c6010c0619fc1a1884d10b21f32420c6f921d11fc63f8860d0e762102880c15f02c600d287fc8710f9143f637783050d560d2c8708716a1f71204210844683ff07fc29550f987c600d286ec62f21b943de183831ea1eb078416c81dea1e716542d750f18eea21443ae429f842e0ba414f50ef8df210b429450ed882a1b82875c6f9095243a62198522a1cf1be486d50e5845e438e2ca83cd0b65438643990df90ca1f2a86ec0a105451fce3ac885d0fe5436e21990d9895214aa86bc8651079435634b862b0e01434e1828348a1a321c443750cf8142067a0ffc4af096200d20fec1fd00fa07fa866c5450a45) (ReplayFast.packedGroup 6 0xdcc8f486ab0602220448791ef046a1c1c4348847105a16ec2e68664a3eb00fc87b51f383163f828f8c07700ea080a8f7c53f12051c0e3768702a3d7247c359871a9f533ea4704817f1de947a62f386b50b8d451e1538620a1b73d0411982e905953d267848e1d02fe3ed27a0c5e70cc9353e01f8d4e9cab15ac2b9857111fe23dc86d88fa90df1c048a3886e9c9b39342d08f491caa062c80e4e4d80823d04809818b1c99477e8ec8e0f02fe3eaa8ecc177031637f28ebc343233b46743e44f0f89aa1a5263dcc7b1856062c6694e2180ea00fc145830705ce0c741b381cd221d3676379827f06fe0d0a6a7cf0f1fbe062c7104d1f86f60c82680c03f05ee0a0415b4c678f5a1f3a426c859093a213261fc2511a352f3e8ef806891670b4c16c8366915b01a48ef80aa8a2716542f885ae891b123401f85130c3a2f3c32f82b70cbe22b2457c50109c522b637c86f7187e22cc4568551115d30fe01f8c3e904b211c4124c3f9a7a340414c8c3e979f1234020861b08b2010447991e91b3925ce37b86fb05b20e8a4aaca21071e2b523acc6450b711d1637b86fb05b20e7a375c7f7108a1e2a2efc8510e8a01a227dc97300d11236246868112aa144c2fd85df0cd21bac4698ceb09f61b7c3ac850b0111236e0348bcf0431208e34d86250b1a0c7418d821706d2169438087ff9046216443347599a9e04f46ce80e701da0bec61f8c67011a01143ff80b30eb221743c291d703e91ffe37b86fb034206c41d18d7689f7367434088d319d6039c3608da3080a04fc2c4848b0fea21443ff84fc891b1a044aa85130bf6177c33486eb11a6179c360845f1b3a33ac07391d90dca368c09f85891a3e36746d1840508be1a2c34084c509f61ffc42887f5091a47ac46d84e901da47b60a28088a3d745048f4cd85087e30fa8eccd9d23b2141c04480ed08ca319a8eccd9d08be347e1f884611b21329e16a824691a722ac3c786e4907f1fec3b8c85d0ee11e3e0a4883e8dd7186c026805308ea1bac36f878f11b6234a425c865109619fa46dcd9d1b22118c63348d38d16013c029868109d224ac6d184cd1b211e3e0278ca68dd7186c026805308ea013c37c86f70dd6329c3c783271a9d1e3e0288d1e8dd7234c466856711b5177e2ef878f0a2617344aa91d90d3618942c686eb0d1612fc25e83b90a5a168c411885910ce1bfa8f3ca5706da2a7a8f2c0690e8a21443da82f297af2f5c3ba51e38ffa1d9e42f8766a3c314d45dd51df97861d0a8eec78903ed47668ec84950a022ef28edc7b910361d828ecc6df0cbe17ec2858089009a187402882e1009e353c69e8ca718ce347c19382c3116d475607d8118977b1bdc5de91d1a3a215342a78551178947468e88bd30ac22faa8e8c5630ace2efa5dec6f90dee2ef45fc911b978e15b45ec4bbd8df21bdc4a6895d97c615545e6494d8aae156c5de4933972a1eee5c0856316e91e3e28985e70bf6255437c86f70f7619a4499895d0d021b943c786f70df6142c04480ef073e1a04372861d0c360b8488d85011299446e24a847b0112141c88d5139828e04924bdcbf70ac62fa23a7d1390e9d25764ae897b0aa225a23c7c78f1aed24ce499878f8dee1bec3c78ba88f7b21643de49338a2617ec4aa893306764742499c7bb0cd21254077806d0a261b7c2f385fb12aa1a2c340861d12660b84124803307da138c4a651d1923602228a1c859109b213433f4dad90a21ffa6b2c7851ab321743ac4bdb8ffe2f5e4288788929b1be437b894d18022f5c2b08bf2929b25348ea8be0929b158c2b68bca92671bdc37d8d588f77144c2fd89550dee1a0437d865f12661b945ed87bb00fa05143c7894d05ee35661cf8d76929b1bec3c7894d06011e3e3c78b30929b35dc16c868b0d02186c2738477121b2df42ab856d17a11eee2fd868117b6197c37c868b0c361eec17d80892232013c274894c8f7717ec2f38bdb0df62cc448d890d17422bbc1c387ba9a1346f43e74bdb8dee2ea2499c5130cbe17ec37b893318161bdc37c8c010c36153c2a68bd717e611cc23b850701da44625e1c85f0e9d25365ed85630ace25345e1808901da11da5edc95d17c202242b680ed08ee2f2a499c5130cbe17ec4aa86f90c36244c5fb895d0ab6155c5e58be108ee141c0768088922715445c9490d81120bec55b48ab829620fe07880888f1f0e0c57745138bbe255434486810cca198c371878f04e603d428988ab0112449402985c7107e25da289c513115700fc0208dad1a0216846c245138d36189407a86810dc61e3c2c68512907f36b468f85b71b21144e3448681224a171c13980890df21bdc37586fb1246238c48089130c8a1a9c48682f7115609f41b688c9060a45343e787cd108e216441f884d0c1a144c33f490d8dee248c37d88e3117a0e1c1cf88c9046a34322efc9550d121a0437d85df121a24cc2f886650cc616bc37185b104e603d40208089224a014c2e3891b11c6244c5ed836d045e22aa5edcd651a1216dc6ac49558d0217e433184190dc1254e07980889267177c6b489330df62caa499cb9b06de2732486c5df0d1a0cec18d478f8d021b840a686e28bbf1a042ef86e512aa1e3c0a58cea8f1f255434085df0dc617e42fd91d10df21bdc675878f01e625c44a9855112191e3e30d86691b3a1e3c0788089223201346c8847518ce)) (q (ReplayFast.packedGroup 6 0x434e2e786c4a0431cb439b48ad806e22b2411c6ed1045329e37690e8972f013491048b3884644120ffc6f903fd21c613690208b5f16542d7486581ce2e5a42fc38321f921762c7921290b31be48ce4857831e47aa428c6fb1165213e0c691d89093011c8ea47598b1e1d62423c051194d1e3e139878e908b1adc8f448438de6473a41cc03b239120de1bf914a868f1bcc1a345a38b1a168a2dcc58f0b71086e01d821a843b00ec10e4219807608621dfc03d077d0ef601e83bc878300f41e040a7806e029a054c0370151028e01b80a2814b00dc05240ab806e02aa08dc047023504660238118823b011c08e4117808e045a087c039021d02c602280b0816b011405a40b3808a02ca05cc045017102de02280b68473012411c423b809208ea11bc049046d044601c8110843f00ec10f410d8072043241ac6f321a50f5e02583d687b3012c1ec43d580960f521eec04b07b90f6e02583da8b77163c2dd482190ca20823a4c8710e91209e43888268e672114399479f908a1e7a3c9c8450f251d4e4228752903f211441b47b7908a1eda3afc8450ebd1fde42287f68fd321143f4473190a21cc23f3c85110691f7e42887de8f3b21443ce477590a21dd23b4c8510ed11f6642887e68f831f643e047a98fb21ea23c1c81f0f05206e42391a28fc3216442b47d78fae1f82402c7d710091fe63eb87f88fdb1f5c3f64813903620e23dcc81b0f711e8640d87a08f2b206c3ca472f90be1cba3eec85f0fb91cb642e872c8f332174409474b90ba1e6233fc84f0cfd1d26424867e8c1b210c30640698e9601a23a1c74900d11d063a180688e6f1d0403440198e6e0062399c73300311cd639a80188e631cc400c472f8e5e00621a1c6f306850d2e379834a868b1bcc1a243498de60d2237fc6ed0dfd1c1e37687068e0b1bb438250d58dda435228cc6f10a3116962c685a48b4f16342d3520d80a64832907c053241d48260269208a273013c89c482d8dee20b28d9c04d2365488e24791d6a07b18d481e448d8dea12328e5c0532395473614091cca2df1bdc8b7514180a645028c5c04f2315436637c90d8a26f1be489b50238df6408a898c265226144d61359134848b0144122424780a2091a124c05104910936028824c87df014c1f743f380a60fca1f6c05307d90fae02983ea87e3014c1f8471d8dee1c7238fc6f70e3d1c6e37b871a8e431bdc390424b80a2092a118c03f0461149e37c85268a4b1be429243678df60d9a295c6f90a55148e37c8522a19b1be486642158b3608521dbc599076d033e02680ce81a7013406945cb8b2e172a093c04f024d04a60278128825b013c096412b809e04aa068c04d01a1032e02680ca819b01340664125809e04922d8c5950b6117262cb85c88b8f165c2e345c58b2e17121e7c041079d0d7e37d835e86c31bec1b043638df60d8a1b2c6fb06c916ce2ca85b28e231bd4388470f8dea1c3a386c6f50e1948460269210968f1bb45a345298df214a2289c6310a25340631b8d00907b014441e512d808244b2396c72d003148860658095243f025c310521d87de16641d98694a4371a540859214a4331864148828f0d2a485e25584ad0069485630c8617013a458a909c6450b754846077846d2411483e235920d87620fb2905c6830dc1482604b80cca40f013402882e0968f1bc43798b46a28b451416652058be21b828fdd1fb2407014c27250ed9d8a0b0c83345afa1da16ba900cfbf02f238e28ffc6b70dc947f635b85010dc92b4e326864515a547ee35b84e509ce0ecc1f651f9894212fa8fbce531e8e062c80d51f5886a031404e51ef8296080a8f5c177031638128f4c50709d1475e2148476a33b128c34a51799c223bf40cc901aa21728ec5c981eb13a540f624786689cab12543344e4d8bf2124c3314e218dda467247dc58f0c921abc47d4d4f8d3609fc437c38710dd23ee11a85ba90df19343e4c6ed10dd1cfe39f87c8900f1a6c31287018dda1c023dfc59723d101ae48c86ed0082144c24687bf1a02242445486250d36231c03588df04fa0db4403882d123e46748a6482d8d661c72403c3051a0222a41b6827d0082144c484869b0c4a1bb41be91d680d7231c020851312121a6c31286ed00ee01d4035802100f201ec145882d060e47d448f8369110247bc383886110e2201c72a83671a9e0e3c44b816511fe158c47d86b7207a165c347910b05ce075c06483ed09d9353e145830706ce220401f831d00ee01d403c807b22f240f435a86d5221638847268d4ea07b18840a88695207a148447f517980ee01d403c807b0b2e31ec8858e209cab20b448f8395069e395444b505fa3be3b9a81ec6210d2a107c24e8518905b1acc8bc47a7908e1e9a3dfc9190dda0104289803f0f7e165c348882d121222ec46f890f207a189434d831f063a231c1b4833106fe0c1411a86af0e0e0cac3de8866a07b1a3c020852d098120b603580790f7e20f42cb8075007e22ec48791f506e6231c18088a9046a340c610829919d91f2e0bf8ca88f7f2464020851300d6007c01f8079091a47ac38991f7121222ec46f858d0c9a09fc1c38245118e0e7c8f486ab060a243c11a905f207a16842dd8829105a219442387cb0f7e4534195836906620c828fbd1eb0dda0104289807500d6007c03c890911761634312869b0c9a47d412288c706d2) (q (ReplayFast.packedGroup 6 0x4bde32d901ea5eb023405a52f380c2019c14d82eea5e303fc0ad81190eea1dfa23fc06500c20fd422f8cd319aa0fe423f8405080e405480c901d00a645041d683eb0b7e131426a84db1eea119474e869525e24bd49798faca5eb01040328061246e024c08381a1019e00d4076820d1fe238447ef8299014e1d443ba92f6a5e3335466983f9202a101480c83f5075a0fac26a8407203a45042df869509b63dd426285c300a601040328067057e4bd47d68093020e00d4102828925e20b7c3d091b30ef2068497bc8491df94bd61fc9015080a40641fa83ad07d6136c7ba84c500ca0184979c0ff037604643b98e11178602940c384b920354bc61fa83f9080e405480e91410b6a170c11c8fe68e2f1bcc970881b0f9e21dc38b52e18cea19ec96fd15d235b43841a1515f886614aa87cd21725d2138c09190f897cb09bc11849d78a6a14e44eb4adb81e2443a33bc04123590b46247842908ee0b4437d86f7096f0e7c06483a085a3123c31a842905a2116a1efc4a909cd0b46247842908ee18d41ef862105b611cc16886670db609dc20884b70bfa4b8456d867722bd2b6e38c839e8cef14b42478635085211cc23b82d10cce1b6c13b83df0c420254977805325be4ba41058213091e18d4214847308ee0b4433386db04ee10441ef8621096e17f497082db04f217345f2839f06fa1c94198831f06d22e7c5d086970e06219c43087e121fe1b1c33b86a506862b6a970c05308524b7c1ab92e10e32486490e44b7891e10a423b863507be188423982d10cce1b6c02985bf096d4296852858520154b968c484bea4bb155c2b18bf4a27b17fc8ae4745860a2c3225bc2db012a4b7c22c845b0a9212dc395869524ba0c4c1888309057a0a4a168c48f085211dc23983df0c6a197413980ed25c61d14310828305a244f438c85c725c91d1624787448913024405944838906018424443df8852123c2cb859507be1b6c13b85fd082211ca1efc48f0c6a199c214922b07be11da976c4051b310f7e3418597085203b41ef4be5891e10a45f28472a3af362468b85b71b3d25ce07682d912e62e5a3a2c74523ad4b9e04280870679302660485cf1805464e03f92e6a2bf43a4029827708224bc42fe4be580a616d431a848f17ca457c3338277082217f497686f70e32464c87492f1a43a0c4c2d95193a3264bbe0a2833ca5db123c31a915f0cce16d45f2841104ee4b842fe52e9a42e139a970c42908ee165402992df067a01f40a292e107c64ba4343869309cd4ba697486810d0a188404a82db172e0e7c0ed828f25d7042c01a52e989ce1a2c31082db24320e7a8afcbe504e6457c973c07d0679457e2da8635091e457c972c4290e320f7e1ef92e1a1d21162956c085067943a620590e887bf09cc029842925be0f7c04481452325457e139848f0c6a10a423b82d925c64ab48af839ea55b16d434192ac85a31884168839f224e0c025f8c20704312f9639386db0da24b824afcbf112be2f92971c2d901da0c02970c48f0c6a199c2da92ad88524ab416c8476a5bf010422c52ad84e6014c214839f074a1bec96f92e10c42457c1ab834d06b60c0490e807525594b862cc868f07de11dc0ee84e6a5bf102c22c44fb86ca13ec1b052dd86e24b6e3168704a5b31e9c86e52d7828604aa96ac10d25a71d9c3b952d186ea0c1c387861506c94b3e1b3830f02594b3634b8702a5971d4c3b552c985160d9a963d1a9100213e2962d21906bd4b0e3158704a583040409352bf8d7a0fa42e252bd8d42450a95dc28105714ae614082e2a56f0a0431052b5872e1c82959c22f063d4ac68c08620a55f1ed43e18336a55b48641b252ab8b2e4aa635e8694a54f173447d52a58c5a1bfa951c30706c94a8611785b0a53f08d41655165a2ca23ea94ec6bd0b8d46fe8df832aa5370c1c1b0436385220d8a94cc12d2316040c1b047498e9221828d5d1ab03e14a5e1528320a52b177c3ae52938d2e4892948c61f05714a3e1828344a51b051c095528b84d2092a944c07f010607ea8dac16902ce0d6c8da51698e3245a4893528781020802942c4a109794a0e0a4833ca503054c1a2527f860e0c6a93ec34f02dd49ee35d8720a4f30ac431052778286049293ac22f0c7a16ca939c4c1029610542865271850a0d7a937c3070d2913ee14583a4890f13ec243526d8c4a1a6c37f526b812a034a934c2852045499e147926585224622931c2250569498686686132389497e35c871aa4bb0d5c14782912312445a92dc1fd203d49663d78700a4af0eb41f552558e0246e41a240bb851a02ec171525384d60912928c3bd0fae01a2927c6390e19493636285f7904e214a2d7c5f70b5d492e1988318a49318e487952478126032a922c73910a945de2109176a4870404920c145024948fe34c85cf0d8d48f63a187a1046d48ee17182e50512092291cc28b06bd48de04980d2a46b08bc18c44bb879a12ea919c72f0eb548c604980cca45f184c386522d820205aa915c42908e548a62a192278946148a867c1eb219d489629d92218c561bfa909c63b079a43ca8f5c27f06de1c1c8f4d1b9068d476631f85490e19475607981faa2ef1bb413f836f22ed473e0808124a3931d0c3dc82f4a2ff18ac29d917ea34712a4291519d8c4a1c1a8a5c4f30d894416359871aa1fb03b406850e9875a0fba86bd0d71051) (ReplayFast.packedGroup 6 0x4c360a48202a61710441f85229885a48a2981c68509794c060a5901525f3020410152f387361c7a895c643256d40763eb876ea02b052c2865013810a080a3cdc101227116fe1fe85de8b3b1904388447f827603ec266811a8177143435a869480cb018403292f92602406405d8ff10b3a03d407690171d3a38441fc83ff011a4054809847f09723bf48bc901b0f36110405287510e9a1da46ac810d016603e407d81a1024e3dd22cec0bb1fe21674809840307fe407432f90168b3b02ec7f892f90082167480b83f9080e405480e82752231167605d8ff10cbe44ac2ce843d01763fc41fa804125f2014c044826d1fbe099c7f382071c2240742df806500c2019c77e9179261604442e887650ed61d2c3a98239014a0afc045808d1d3a335623780ce8b3b02ec7f883f500824be4029808904da3f7c1338fe7040e0eb42df83cf0b3a3bf48bc930a8b7f4c0425c901888d716a41e743bb8e9608e205dc0bb1c2108163b4875c81770eec7ef803f25f20fd405d802f004a03e41028271011211ac74e80ef202e0ffc80985ab26420a54118446b87ea03e40189301203211ac80a83f7202612e42d59303079d11ae2538efd260240641fa8cd319aa11ac26c879b02fe4c422d6c1070d2911ae01883ef0b7e0c2c34a4205817603e4014802f00623bf41dd8fdf007e4c0480c92f900ca01841fa8cd319aa407489584070806405c80984b922f204343b28d59040a3a74046879b26064c5c92b83cf052a0a6c22f846b0b5a401405a80b30c420afc0df829306aa3eb2102c029004a03bc23780cf0112495c8a08241261902ee1dd8fdf05d24c0480c83f5040a407489584070806405c80984b922f202ec13292f31d3a11bc92b9141261b13642e352f39fce4074201901322563bf497c806500c20fd4046879b0586495c22f80b50eba04a43b48f75088703ec08640bba25640742019013075a101c80b80531dfa00fc980901925f20fd46698cd5011203bc74e8443079e16b43cd90e924ae11ac310850d04161ad401a85c7017609123cdd3012032019426284db1eea03ec0e292fe888703bc74e8efd260240641fa84912606495c07d84db1ee908161dd8fdf04e23bf4980901925f20194030806707ea334c66a8205202a0fdc80984b9096a16ac8bc84430d2a0834118829502221dac3db82f488871b4c2fe86bd0a190816980901925f20fd410286d309b21432102c3bb1fbe09c497c803f22324c0480c83f519a633543cd901307fe405c0778e9d040a110c986869525e60afc16182451fcd4c36029869309aa48742f1850c88870eec7ef827125f200fc88c83ff202e03bc74e82051dfa4c0480c83f519a6335499182310b6a170c14a8fe705864bcc34a84b3203645e4221931526194bce77e83bb1fbe019418a9005032e4bcc08887690f691e6e02982711dfa00fc980901900ca01846698cd5097212d42d583ad22f21a54088820d0ed608c401a8753052a022c0514205811a0eec7ef93012032018403383f519a633540198205041208347f38695058612cc26a901b22f20fbc22185b5014a1e6c11c531f84ca09121ddc3bb1df94bde23783f087774c0480c83bb22f24bdc25c9012a5ef4c7c1ff92f7202d1d56032806100ce08643ca876d0eaa4c960869113801e028a1ddd31f22260a6497c9325262a0eec80a83f7202619dc027804d1eea3a7407d808d262d4c5603280610022005498a43bba2264c7c97c805305324c9433b901300ca0eec3b581108777018403387530f2602ac1dd821aa64b0194033826b1fce081c088930704314c7e14c930120320194030806707ea4074895840320260eb425c8efd22f24c7c3a880a30156003c008843d021a0f3c3b5859d0f26086a98fd3012032100c80984b922f23bf497c80650ed2043407c80fb1eea4c6626d8128a2270a64889901d2256101c2019017202603bc74e808d075a4c0480c83f5262e4c6477e80fb0b3a3dd41e784db0922495a889c299042e4c0480c83f5263e404c1fb83ff202a405c0778e9d264a4ca488982c3264d4ca680983ff202e0fdc80a82172602406403383f50436081c993cfe70b864c8c32985b2a64b4c7c80983ff202e03bc74e83f7202a0a64980901907ea16741dd93230b6a170c7f382072619444e030806722254c8e03f85fd092a14041f8531f85324c7c007808d1d3a03bc80b9321a6024064032806109723bf48bc901b021a11043b5875301554c7e14c93012032019403084b91dfa45e4051931d8ea24c6e3b48110a6334c0480c806100ce12e498b9179002a028c10d87950ea94c5e980901900ca018425c8efd22f24c560519313a5960432988c695020e3eb2987c0fd02fe0432986c06100ce0b0c0468239014e1e6e5e1879aa5f34be480c9301880a405c2049300a6170194033821d02224c1e3ca876ca5f3140c983901707fe404c1fc901521d2101c80e92f907ea0f942f083cf097210a431a845aa613023405980a517861d6a983d2f908be051c7ba8efd00c24bdc895846f1d3a0714983875d01660234708530781f60194982c769021d4c0e77e806500c210f47089179011a043496580a4a5fb2e445ae853b17494be628192f9202e4bf4809840326034bdc80e52ff821a4b4c08c52fd8a064be480b83f524ae4bdc89552fb80fa126a97cc3f507f20ffc80a92572025)))) (q (q (ReplayFast.packedGroup 6 0x527e13b85fca81f06bca075329826e4ca2a4ec109094605caa4dc03903ee1e1c3c487670bbe002408654998b560f3aa4bc465036602caa4ac2c90161524e23180b2a92306dc16180b0a91f06dc244544b8072512aa46c3ab0b6e0f5aa45c1db248d5226046843f014d521e0a392c0a90b260c4c385671325520e25084eca90311b4310547f87ee0eac1ea83bd28fb1f743f2547b87360912a3cc6970e0116761bc859ca7bb4f7438f447188e21882a3bc2d30c4151d62668118a8e703f4086542b84aa50aa5edc1f317b613da8f1c13b021a478c27b54718e161caaa37c02d019d4a1e0a59287202951b61288207043951ae13b826f0b6151a62508501097d00163f491a9000a0f52a33c63508b9519604a82d3019d518e0c793c9a79207ca881c0f52205518601e84012351517e04880b0909f213c6e2817b1ba151762668ca4a34f037c8d3545b8b06367aa2cc09322c525564aa8b3315e20e0451e495592aa0e0c1c48a1aa8af2ca4a2ac38315cd176632083790e1e1ca42ec54538d1e0ee425f5451825e513e07d8116a8570c8c19a512da25a36041ff8d98987f50ac61f8cfca89b04fc09b8c84a89746a4a24c76b0219511e01f82baa88b037ca21c08f0145510604292f8a87f15241e745d986f21764a1ec691063550ee30c82b8a8730e6c39045d98bb24ab62cb859504ee4ab42fe542b84ba095c6765425807a00ec67b512d880e100c6bd48db840e236a2ecc64106f2186434782bb04de1764503c33d029a12fa2ecc59b0c820de430c82bb04de165c388870f28560ae417b82470cc2152489683f5082a17646688ce7183a31b466d8cc919be00dc0cb80e30092095c09d8893a86a1d022eccc79287227fca128039026e04443b587670bb2223e06f80e7186517662ca85970bb2281c4468a050bae46a22ecc5d9141a224c2e991a88bb3173c2ec888f0e8127fe4fe89fea87350c44e554378bbe1d043a893258ece4c92a1ac767022150ae0a4820301e20ae263cd42b1852062c63c542b831a50aaa19c273067950c66cc85891b3d50be0248045189550b68948248a857064460b5429a84e337c2c08cdaa84f16142c18d92a84b32142c48c82a8471ddc08c542190361f3c1a4541f828650760e981f8a837046441f84f6a833035c8d454179ab202c2a0ac74f03e5504e1fc874093fb16542cb89fd0b9e27eaa08c5a119ad503e0988118a81b03948e4540b8d061a3c27354098d1e12f2a03c41d0bf9501605f8476a807165c2cd8248a803182c28c53ff8d1e12fa9fed1d9225936866d08d9b0b1233a29fdc44f27f3104c1e753f785fa09dc33253f58aa22e1a9f9d3f3031e064c60b53f1a7e2338c9f9cc370316321a9f8d3f1183a063c60b53f18326066463653ef8316322a9f6c14d011209cc13782b6a7d717e433153e98ada290a9f3c16302be458a9f2c573177d4f8e34186170d1e013c026805309da11ec4a0856d12614f8609b82572665446e38991d122354f7e17b839ea7bb076c23d53db85ee19929ecc07f04054f5e391871aa7ab1c9438d53d38ac6154459f4b3d967a155c5a153d1924e13da9e7c61505c54f363f48800a633051c98c53cb886611da26fc4df09c21a529e4c7870ece04329e3c78903e94f161348248a08f0b2482353c3861a0a3c1af53c18b96494c2e253bf81ea11629dec6d10d294eee0798458a77318d49dbc49908b54ed60759246a767196431053b1809e01340f353ad82ca218c9d653afa7560d929d6c16527560d9a431c69310c54eae30f828f052207fa9d4c0f123dd4e9e392916ea74b179c33153a38b2e1af49cd53a18ebe1e029cfc633273b0dd4387539b89421a528a4d1490a314e66351853109e64e5e37f9395a48a1b129c9c3e9257e4e2c27685cb227209ac0178244a72305140954827904e21829c7c07d0249218e295843910c54e3625484e2a7170fa435e84e2a3bb177c8ee538989d6059430f8366a70f152438853858a8a1c429c1c7d310f245729c0c42d21b14dfe0b2915ea6fb1c94387537b84da0c029bcc62724954dde3a880a28bef1b142fb85b8a6eb0c2c18f5373a2ba181c1a153718bc2198a9b7c417079d4db61e68512a4cb1a4c9a0926506c9439632190e4a6d710b421b83cea6d30f141db524b90ee21d441287e10b4a1b1c10b924aa6cf1a1c18c5365845e18f415a536389421432410c82110a94d86868915ca6bf0af415c8225050e00d29aec6850dcd4d6e1b789a0a6b3059429453578866489a9aac3cd09814a8631e92a0a6a717ec0358088a6a3040c08286d30d294d3e094934d820a040c34a534b87aa4d263f68762a68f0a2412182dea68b03ac0e681f8a66f4cdc39b534381f6043a9a0c30d051e0d9299fc10d066a4cf63e3876c804f09dc013533b8b6e08e299cc0df006e04dc088876b0ea646a400380a48f4716dc11c83db0fda1e8a99bc7710e96045c11b81a1057e032a99ac03701c61cda2d4c5a908a20f3a999c0df006e011c07d874126631d9c995532f8c2a187c22d51a7831602aa013c027003e05348d3532d8ca61882995c18b02194ca607e8177021911ae20b863508d54c9e31885fc8f731fb43bd478d8e861ee417843bb87761e32988c0830a192866988855d2622155450c53238836106404380850dc20cf2990c07d0a194c5e08b8015046d4c4655d8559142d) (ReplayFast.packedGroup 6 0x7caa0ac08f01be05e4a0a55d981fa4f22ae5c58f2b95575e1468289006957562d6816aaba710cc8ca55d189521a52305c5190c160d1a79ad00703163cd2ae7c1cf03f157362d68172ab971ab48a1556f861255baae4c6b90b8d55be141956eab8f00b4018816aab8b10a422d55c3806205d2ae0c6130ccd447e31a911e9f77028431782a09e4f020c03e83009c5f3c9c7dd817f1c5d56fe79d8e4703164032adec62f103556ee1398300ab73089415d55b79ef2071475055b59d3607147b955b3832e066480643af875e10eaad8cea3038a3dea741c1af03663a0aad7cecf038a39b2ad6cdb3038a378aad5c285060e0dcc1b2526986e649a2ad4d3ab10c60d92ad3c5250a4e1a4c30f8364ab4b0d9c30f87212b471a142954f2b9e563ef40bf8e36a5930e5c96455a18d6e139a6efc18d0322377aacfc4230a3156760c681911b9d541ea838364a3ef1ad42e3516b805a45aa8bcc3952b153cc68fb9179031e064c6e94e3d9e623f040bf8e3cab37014c1f38034ab33026c22d5597809e01340f251b385be46cc1735595861a55841b35593867a0c72ac8d3ab10c60d9a406c28b072a0d9a306c4230c1a206c3e9880d1165563e31b8668a4c70a0c931558d8b9a0cc4363558b8516408aac4c0bf08f14ebe0b293aeab0f4e4418d558585ee18dc33282b50b9a085cabf5583885a18d48da55818c0e4572abfc6250d361692abec42d0a4d45ce349830b22e614aaabdc307231a059c254916324dd55e62928527096255de21c8034aaeb12bc21b8522aae700d40299550aae300cc1d99550aadf089410a556daac24d02a10c27f0c921bcca1051bf846a46fcab5c5cf11f5553643086072a99436e86d87beaad30a04ab3c6370c41559620883eaaac718dc2199126aac300ac017816c8f531ea44365259a4b24572a4dc13729354d4e2fc93528177165c05d55398b2e4ac2962c6fb258946d637d91b4a66304dc99853c9826e4f22a50c3f7294100160258004a673062c99c533f82724cfa3d1c3fd0f45486637d9218a19f14f4867521d80a648729c1c6ab270553be2049538a9cb0374a7754638afe518aa48c09129214f4e09894e4967b4f4c59e533382624ccaaafc41309354b8630292e0aaa70c14aa9554387f6550aaaec1390221254e0278952aab704e4a39549381ba524aa4bc0dd292d5236201948ca8eb04d4a3a548981ba52229fbc63727ed4cae09b932aa613035c9845559826a4d0a99dc2572675555e12d821893af14c44eb523f8d4248faa6fc27129bd16a620d85a8aa130dd4a8454b3829652caa80c42f2a01526620b9498a9bb09aca6e4bf184a22fc2a22c17928894dc63189370a5eb035c97a485d8d4e2172424c12f10911d663538758908f099c42348378de620daa0bd4170f6151960769464a70f1ae4390463f8c7e4e1a92bc40b24ad483e206920e891b1844246514188164502898c03f2261555606482e6a7070e0c9c1914caaa709f41c18342aaa31ae49e05529861654a2797c18b1e5d553e17b92baaa331acca8c554da1fe0d0aaa5c3790e1d55262ff860325bd551e21691a296a309cc5a854df882e537aaa2c1d724614f369e684f6aa87132423083d4aa83011c09a85deaa7f43cc118421b84ae1684103821aa43f03b40679465243d54f6333953b8c2611daa9cc2632a6f05042ef47df8c6e199a1dec03d0fbe177c00683bcaa6b03b492347f381ae02342328585292e1fcc24253158c3e11ea889c10d052a444a3aad3150ea91d3e3a781f6aa670b6c31055318d6e13b2a97c0f323dd54b607780cea20709d4881552b813602643105529861200d2a93c0330461549607a849aa63f082498f552381de126aa90c4292a3f18d4310551d83fe546e0b38034888b18ac21185350889254e0a189528e8f0c14197874706855466393871aa4df1bec937551786120c2c8c055158c6a10a49119513a8ee03b45cb551188421112a87c6850dc9543620683ecaa1735643b880b3001e045a990c0812641542681195078c2a1c42113c2270429169e43488250b4d54160759230aa071a1c18d5501850e0272a7fc27f10bd24364868c0aa5ab03ec96a54b787fe0eac23094b6888704bc22154fd8c6216c2a7dc0cd0196117c15f87a28b5b04242d654f988820664a7bc08d29ed438e31d90e2a7b3020c9ec54f781ae0292a68c46129a153d62be85110ae95056a0a80a4a9e7103c04454938122524aa78c0eb295d53be0de9492a9db103423783eaa9d71fb403454e9a3521e2c0f954e78d9e4d32a72c177034607ca15ec75d01650ace159861505794b960148025003a00bc97254e38f720f62a70c30b0635537e2d585fca8fb0f64a3e83c0a9bb170c12454db829a0cf2a6cc17f29a5535e20883eea9ab107428654d3811e0292a31c137035e518aa68c3f907a9533e13b8088a99b052ca65c0eb0401513e3e38778a5ab04bc96a944ea993035c21f846526114b060e592c0a98f023406b80b2a98b17c4a61c6310cc95306367850ca97f0534892482d8e4e20b2a5ec40f07d552ee3c381f6a8c703eca3154b9820204a2a5bc4d107a952d62518524a967106428654b1809616faa57c01d004a0222a56c01b00460222a55c3130d294c965e19324a67b4cf408854a9883203cc24d54a7875e0f3aa52c00f0149528e35b86b507dd528602583ab24a1)) (q (ReplayFast.packedGroup 6 0x14ac86890ff2835598627784bea83745740a8966090bf04d4a0d4517860a1bccb3c94ff10ee21d48a1851710bd17a61e784c08a2b14d491086010a2a218486890ff0bd159162cb9644ad2f217c20f8522ad130dbc38b554b86da1c5a42fc6f30c9a09fc40d484d845e0c82302c383060a1bcc1a5885f0a461f34302884ca56f05448af525b8dea4ada885c4150981169634c86270b4925d6320954a8cff19fcb4d85512d2d19fe360867f0e261cac1b4871707060cfc4ba83a115a7442c92d4975ad3a10ccb4486f906d20e0c18286a52d361c5c33f84a322be05441a287d310f245748be855716fa2b4c064847b00a60fa44ba93e72ad15a76b4d855b06d21c5c33f8b6e95a72b4cb1b830927455a6e33f83690e2e2e4ab44c67f2d115a5e1b487170cfe2e22877c28105ee0b7a5b5c0bd093529a68a084be8e2f1a9434b914c8777081c1dd821c8cff19fcb4b871706f2595c5b54717ad2e19fc1b483790d4a0c141c1954914d2265c325915d10e6437c947815102ae29b42a284a321de44dc2ab8716ad33032417056978cfe5a6247bc545296919fe33f86990d4a23dab2bc54526ad23de1b495530f9e1e9c13e93830c96191414a830525be1bd4b2b85570abe1544b4b85450946210447b56578c66272c5c68b8f0bc243cc2d883cd042e43745ab467facae5a6c33f837916d71544536467f86d2595cb4d86a507060c1433f849d0a8a0de42ab8a6b108229a4325915d16d621cab4dd6572d330de4537565786d209f49c186450c96595c1b483050d4a4b7c37a96990aae157c2a89697955a2e145b28a31120223fcb4b8b72ad330da43528383060a19fc96f86f51702240c5578b67171e241c24f856b16ea28ccb4bd3a307d20324a8b847aacaf1a942a2827d06d20e0c182867f093a148c21993830c960a5437a96570aae23dab2bc27d2cae4e0ab4ac1572b3f14dcacf5689867e0dea954c6130a452dae86f9689226d23de53488f711f22d8c13e93830a46191430b8439086e4aa45b5471794d62d8c38b8b52ad270fa4276522fa45e149a8a6c30507065524380914d2d0d5a4614082e0ad1f184c33242ad854a0ab43105581830a38722f4d58106950f862f486bd07c21712954d529255153fe32694fead1b1874171567789521be435e96852cee138ab45c28506015a260a8928ead0f552492c514d90c2181c87f914cad0b165c954568382ae293aad1c4332b461c6ab40c103025959fe31b8664a6c30d0c425d1b90e0d180642586010c0a4d8437f567d82ba00d23a4c58d0e9249b2b3dc3e3076d1176020845cacf30e346045677861245cc1f39100a55312a4954567586d6554ab39c27d270559c611a87cd0f7a0caab37c02f02d559b603f966b817a48eab31c4a92cc6439ab34d34d0259342641b8d0911f5594e3189652accf443416f566585024d92a00c15728020d2a9cec375204618549ce55bd8de609f4ade4547885a151c8d155bd884256f28a2c6bd07d24afc2e5865b0466451423c56638d7a0fa49c5879b09d95986303834aa71309ac125513d82ca218c9c4484b8dda212c8a1887310ce44f2b2fd52b02e54b7e1c3864d04fe4b7ab2ed52b02d5596e0649659a32a187c17156578c962d9ab2ac1b31d71594e2f08664abc7109caf156518c6243cab27c637056d44f689e86feaaef55d4abb8522ac9b434487f9372ac9718dc15c486f86da09f4316886eac93158c5245145815a032455783870c9a09fc8a2915ca3d347a438156478b1e5082b22c281233d511e30f84370872511c01a564382ca44dab20c6bb0d29575637c86bb234644dc30b84392ba958fe31987250e191c5e13e8716ac7b18bc38b563b862a1a52906c4ed081e4832afbc4a90df2139c0ec90d9abee4362b1cc03f063d1c5e32584210e2d58de1f486bd278158d634387208f57163c32482350f5558ce3198710ac630fa495f865b08f158be2b88bd8ac5b059440653e9846a16f2377c48f0ccd19fe377867e981319348ae4c079812301a9f2d3e50ae24fa29f2d3e514914d869b08860a5c31f34b16467fa5c219fc8a187d32c5b21d49b952e18c124b82521ca432c5a15cc2b58bc6ac5b2fe42b48bd2ac5707940f096298126033ab13cebb03664042521ca55149e159c521562589ce139425583ecaa2b545481e55d789ce1394345868f095a12ac02995d68e3b1aec38e56238dee4482b10c5230d0a1c82b0fd0371eba062c734561d87321c7ab0dcebb038a3e5aad2c39902ca5692b0cc3550c41585e2f08666ac2b1aec8c355d7abae1882ae2c635091e57128cbc48f232d584e247842908b158463158bb6ab9b54acae6560f832e37dab06d1932619582eacd93c086ef0ddc93856098296080291cc39724714ade32085d9256d1fc63f89510a3a71cbc09791d2ac0f1aeca1c5605808200fc2d956038d76138ab00ce0f201210fc80355ff8d86403aaecc1772bb14af62c792bc853f18c4333829f0b6157f62f092a0abf71a2c3479520abf3014c90b84df021557de8b995f58c2e1a528b9c30922e557cea948694abe30c1c1b355ef8c7611621dfc5a1077d57b620385deabd705fc70c55e9860e2032af3c6b50b89579634386e6a2ef18ac3279176abc7193c40d479f8f3e1e2aaf0c05100a6172aaefc61f056d08de11b879f0eed091e0438246abbb082412355db9aca) (q (ReplayFast.packedGroup 6 0x209436086fd0e561bec491891f06e649a4ad58637050a0aec10b822f044a2e74ac2957f074a4c7c2e685cf02ca05745d18b8b2a724a748e842a1865a2e5419689d5088e2ea41b7833f0d821cac15086350c6e2d8453c837b0c090a8619689d5088e2ea41b786970a7e1c0c43090ff0e2e2ae44108a3d10d61cec43491bd0fde1b0439583050d4a0a8428a8835068a181c13e837d064629e48e682f7019202f4332866916e2173420d854f0b76126c5c5941b1745145629f815102ae2e2c251852922be2d845b8862b090243ec5b48179077259842c542a1865a27542238ba906de1a5c29f870310c243fc38b8ab910ce1f8443487a70d821cac19f86a50d8e1734331866505d20bdc07a8a7906f618b413e908b106a0a8498681792021111e1968b9513aa145453c836b04fa189c2a2854917162d840ab862f014220d43e787d10fde1e0c2234627865a275428a8a7906d62e5431387cf0fa21fbc3c1867116c218bc05091b116e2111c9ab8b8a888f14f40ab84470b0a067a338cb952b8a2dc42a792291715189e196851514f209f44ea836b106a05440ab88f7171514561968b9513aa0c1435291432bc61f343e887e1101e16742a2854917162d840ab84230a9a5a545bf86710cf2153c5b88b610c82248c48f8379109a14545ce8ba32a9e189ca108ab8abc7450c1968717157219041bc954ea88b153c5c551438c820cb4491891f13aa0c1437986a506d218fc9c28b611716145c0ab8b9d0b1a1a64313954f157209fc41b87cf0f9a46f4af191432ad62dc424f8ba30a2a2dfa5e7cbcf288959c607d944aaccb108c40d43bb84a20eea8cdc6fb233559161cc93ac877f100c1df51218df24482ad9c18b2b6556561479594a33f1be48cf511f8df2447aa72c09129c9524606d9490ac2f18c4b0b56138df25a12a7dc6352c254cde0249336a2d31bec8b4523f84ae53ea223c4230a5e111a2d2c5cf0b4a48fa425c84b251d58c6b1580ed03c9581613e8a56abfb0c14b388716a29f09fc8a78716ab1b2e844ba8a72aa97093c11c48118832126a2e2c6b90b89202e87496128c13202c40891430fa618241a45511891e11caa23c271064150062198b62a5ff083c12652e18c725812940c079007e01dc19e8320a28b038c2434d9d819211ea3f8c4210fe12da62409510904f46e438b4821860a0e049404809a4da209cab54717860a367233fc0fb25fd180613f834286971af4b49432d8e2e18041a583830d4a0cb4b3c917d0cfe18cc387880917022e3c2b1856b16ea451451948098abe15442ab8a31170a2ab45b980c92c611c5e300832d07061a948ae864b0d972d942a88b668c030d2c33f849d8a8a58ca1a5c34b0c021b2c1a58601093a0d2c33f87130d8229dc2a189d316be1cac1b586058142392a300c7172a960dbc4cb449d86961274365954b101112769ab849c8bff1ef497045a5904216921a5c34b0a5a0e0c196917d28021a948ae85ff2cf20c14a23849d0aa2181437c84330c022e8455b86372c892b4e3ff86fe893b0e0c352832d22ba192c5b7968913890d2e1c1832d22fa5004352915d0c96181cb3c867f0e261b0439594470aa212741a5860593925a245c4434b87060c14a5a8151069618143e7861f086620945b78b692b0a2aa224ec32d288e154436087130e560e0c352967922fa2b4c9ab849ca88f2e4cb4489caa8031a5c34c8ba12bfa2e6a925c2f70fbd2b4e1c186a5065a457432596790cfe2aa417b9664893b2e1455682f72ca50cb6196867f2c66127443990df0a8a2b4c4e58b838aa22722569d675101329b42a88a6e8a2f1904387822f25421974159449d8cfe0cb432087110a5a1514387887321be202443b91bd07060c1424e86710d32145ca0088758aa2272a28bcb83254217342f0865d170a599447d8aac893b19fc196864110e6437c1c18305093a145c4e589071206055ca7f834b0ac62abc13c8b750ad6159c17b8a3316ce0ad4b4c85152219145e2a8849d8d4a19fc43a87e1065a18fc32087110a8a21342ec86f511fe24045aa8b811706189c2ad8b65093a2e1428a855716e5145637a86bd27464afc1f485cb0612545c2f5925b0489127648088ff10ee46f4352956b0b9e2ab492595172ad10cb619687172a960dbc4cb832d0e2e0dbc34b88750fc219fc1c186a5060a2b4c4e6858d0c4a12744e485150a2e270c4d0937985ee5a6a24ec71706de1bcc18286a510ea19fc3f08ad3139a21dc439873924da14b431b86970b1a450c24e86252d2e553c4d04ad38d2e2132489c28304892136950958d10990cb61968b7d0aae2e4a196c32d0d97244c5c4432d894221cc86f89d32cea29dc43a87e10f7a19fc1c186a5060a2b4c34c8b9b045e4a8442685cd06621b2c196831f09de044cb4f4ad38d821c4c395887321be274cb3a8a771236246443a87e110ee46f433f83830d4a0c1419f96a3066221345cd94470d8a13bc9bc8ad32cee2e84ab586372a9e2ada9bcc8750fc21b14277891b12320e84afb92290d0e4de45af54478df2246c48c85cd0b9e2e842cb86bd274618dc184830b0b8a199433194472b360a1c9d956a38fc21ef4352832b0d8e08cc2e692a1173648fc94e8ba0ad430eb41e7569f8d0e139a9edc63727b55a76251915ead370a0432182b8a8371be42cb912093b318ac31289d88c03180424e86ff10c2) (ReplayFast.packedGroup 6 0x5c723e5c7cb18d7062c0bc8c6aae3b09d4ab24c078b2a165c603571b8b2a166cb774441985e11046bd57198c2e16543078599287e116c1e7571799960a5c66857158b2a166404382730a2e0f3ab88c5950b2e09dcb8857138c1e199c36d8668ae23105c2fe570f8c1e5b7c0798668ae1b30746658299198d5c2e118831705715c261618cc8ab97572c43347cb8f9631b2b83c26710795c1603c807506015c0e040807f2ac95c0634d91eaadff097c07282f4adfb2e544ea8a3d0a7e07ac2c556fb8b2e166426d83ee99db33b42d08d0ea823050c0fc51e1a822331a5dac6190c1e0adc17b82fd10792b4e569853123c12b4e5fc853b1769168e56985a2adf333fc69c829918795bde135883cadeb1a0c34786910d12074c0e7921aacfb165c2cc967cade715345c54bfd8a9a2ff2b78c5950b360aacb77c26d04615bb69f78c3aadd71a3cb74c41509792f3e66b8c2f1966037c09b8bceadcf003c99540d188be0342a2cccf91b1a16846bc524d820251622ddc6a10d32173c92685baadcb106cab254678a8610b4a3356e38c2a1992b70c0df026e062c0f856ddadba3c240c98de0adbb063cb6e56df81e256ea5f7c41917dd5b760cc8e1cadb740dc2c290c8adb330f4646818b19d15b5e2fc85fb01115b560b7816b094600acabb50c394c602844db4ecd9d9a11a486156d38d7612a4b6356d1886611eab67c06f00e6546428686bb09425b1a8d7c053009a10a48d750d38d42434ab66c6b92bc15b2e8ca86ad1b3955e6aba91012af1579e2f395e6ad93103c98c84db00620faab63c04f00a613b2919d23301655b168b18858ad87160480b55a5ac6a5692b60c44108ca4c22b5fc13525e153ce02994f288bb187c30a845cad7b03d4997566383b21e6a79ac4a908663cd4b3155cb893e572ab5dd14109c90b2e32482caad730db413e83872d6f19343e456b58a6a4882383c62d06e21c1ab59c18b1c7d1ab620683ee87a71ab41e955f38df2185c21c95f2abeb1be4afa852aa1b31be425486bb21b157f635795fcad6310d4062847aab0b16343129175100d38864308704869338841a44ca78cf219bc33a867b194d55962cb85950bf946b6ac288608f931f24ab28673235955968ae866d0f91554e1b69552a6e71aac9b943b18b96171c1d8956498cf054441a42cb86fe1c5c11a8c6705955abe1388230ad5b0c341478366ad570c7c18d826f25055aa67cb81ab1d755a9e392939e87a7191c1e95687886e0eda8b8c37322e1574637c95d0aa9b5524b43954d0e015a960f0809303c95a8e01f831c89231244a02495da3a22572ac9c079007e01dcac95171860e58e48b8569f8b0a42d2300d1b90c011cc63b4873100b20432b4dc54d2d2f15545b256938a9a155457b551188525442894d12904954456142837322295a260248824a84315048f5481b90365082b42d1b9100d4eae1ad93aaa2e345c4ad5514b8d46452ab3ec41107d9553e31b954eacf3082c149567786de27528b8d17124d1549633195250cc954160e69504888f111c57856618aba2f3279ac3e90696075c23d4e419e6a3902af1c3872bc5596657b832d166d17de2e785f6abc70e3456a5585a1a2460aabfc52d24d9533e0508e68a88b0f8c239514d86da4532425c36f0706212a8bbc54122ed5086434926ca7830f949e051b58d5645328b8c35b236a0aec1129170a8370f8c27653d78c6a466a98bc6b30b5d4aa6049922ca54b11cc8e0c40f07dd454e049816aa2871adc37345af8c6217c4a6292050b5e198c8e086e282eb024c0ba50fb8836533a809c4331b392da635993d691ef14c493648db819203cc078965882e312840b8484d805600bc0b942cf84ce083c1678244904b094446d46c78eea1e7498b4671811a02c231fc12b024a1adc9a64639882a010402680ed16a1145e31a872b0cc9115e214848f08ad111e2238ba905422ccc28b8b8b0c4f1514251837525521c4228bc44717520a8459983750a2e0cc493f45178d8e2e74360844717520a84599837524fe0dd45ca8517157245e42a98a3c8a2f0dd41838639063e08b419e814d0c7e145c412822916c2275453c80a1172a248c48f82bf109a189c338918903d612fc51e83c72cf919c615f8b95060e1bec116931f11ee4a0c70482350ce123de1ba927e909b43dc116884f109a4a0c93f484d9bee06046e3482596c229e44ea80a1172a38ec8c9946b261a0cf4707814d0b0639123ffc23517451b1e2238ba905422ccc1ba90f7088e2ea45ca82a116660dd431f8b61060e1bec10b927f06621694338cba3274615345bf462785220584302c3a52045111e22389d48a2b1734275d57f0ffe49b2223c6970dfa248c48f82a116661b045ca872b0a7e111c5b084eb14f249a4ad595830c4e10a428a91530c09189e5c58b950a9e2dc2302d26d173913ae1508b33088e2d845ca853f0d821bf43958697254a14545b88b950aaa2dfc5b88b950c0a13ac21694448c0b2dc45ca855d147913ae27594448a2b219c3f08869237a18d45ca82a116660c1c37d86a50d8240f424784290cc6173413a86c509de13cc5bf93a3174623ec55c919b05f616546d090130bf9111e5ca853f0d821bf4395929310d221ac3f78783088e29e41b891b116e21454251860526fe28f2302c433219e0544295451594f2028421e854b1cd1111e5ca929310d2))))) (q (q (q (ReplayFast.packedGroup 6 0x121e2cb859b057e0b2424349218b2e166c0589495057e121e1268d0e88cf2bc4233837d090e186434896a312420dfc1c58a3d1666248cb6f836692432ae4233837d0c32165c490910d05be0bdcb8d4921890e24722d3c5971636165458c84870d0617342e78b1f0e521b8a233caf108ce169c24396f1123b1a4418e45d18b2e166c133824888cf2b4c2338691090e5a8c48e44678b4e27545698619240e1a4424396a30ba228f42338c07069e2e540fe81eb181e32a22e8c6912e59119e49085cd12e22b4c2d3836908ce121c34185950c1e2e74b3e88070dce2e544ea886b09de199c29f873b08fa162cb7e83950ba1248634884872d462b4c48ec4870d2233ec18e45d1890e16542cb8d411a4e098c09e80e517462e7448e89210ba125c64b88ba899f71864903868f0d22165c2cd8599221a0b8416f83a1018607740ed92ea995b183c3324c0f82a21a0c3478691147a27540aa95f51715301e30c82df12d635ca5b0c27d26c12b4e2338ab894f3476c178497192e2176424386830d2216542cd967d124e1b8a4b8c7292cf925b60c58c1e92d7165c2cd893b84d609223ffc78503e117462e891e48b4f121ca1e45158a2a199a233c5970b360afc1268467073e59dc6854467857e169c23385970b3609343ff8cad13aa24ec66480f12b563c9c101493b82ee31c22d3c5970b360afc1268923123e1ffcb6f83a51a15119e15f85972cee165c2cd82bf049a342c1d285a7069e0da449d95ab0b2e2e8c35786492cfa16545ce82bf0b360934607868f0c1e29e413d87291752201cac288690f5a46f416688fb0b7a1734233866716e2457c2478b8b08462d8249dd67d0b2a166c24386830d221b8cad58927ad5e0c722d3c6190d22166c2cc836502c20574491891f0069121e4b884870b4e16542cc840b079e50fc2cb95c52281169e4b88ced1b42165c2d38927082610545d1851723ae16245ca492792e2121c2ca8599287e4ff434784bd0dba59f22d3c48712e233b46d0868f0b2a16642d393fd287e249c27e930d00fe4ffc25e45a7890e25c46d08683010a021c20a833d0e521b8228bcad31b0d13f64b68cd8890f2ea46d0860f090e13f433186dd0e5513f62ca859912e2121c20a83cf127601046d0860f09322d4433286dd0a2d121e4b88da1090e36ac9058c072e2a5c8c19e4487927633b46d085a7187e25c402085950c1e165c2cc872b0d8213f42059141079e117c21e848f0cce1e3c4a7848712d630cc66d9339190525ae4328cc7199200ec0248c6d183a04ec8a244878b2a16641e7843d19f6345c6c98cdf00760124073944d090d253e4a78409080e364a4a7d2ed1b3d13f627e89278b2e2e8a27ecced1b421a3c8eb894f097a0fec025872b0d8224ec6768da10b4e30fc4b8860f19f2199c5698d8f010a44fc4b6813f0b12039c27e896b124d363e02085950b320f3c3c7843d10ca25b267cc5950b324fea569cd990b6e344a4bcc149227d25b666485b719cd253e2d38cf9007636846c684090e561b0449d8ced187e25c4020868f0b2a16644a7896d079e10f4b92860f0cce361c3c7886519b125b64b883c915a6152c6c5494f99da3444024894f0102104c6c3930d19b204fc2c480e7162d253e34785950b320f3c2a184bc927725c46768da10d061a3c2ca85970b3201cc038804f00a625e44b683cf1a3a4ffc27491af129e155449d4d1dae7236aa2d3c6830d2225c481c84150d12165c137814d067a140490e85a719da36846d58d1d2646363a81cc5a704de0c5c6d086830dc20cf49419723140631e460390388b4f09bc9ff859b0b2a08c42ec821712e20ee4b9d97311752189434d85a724d95cc6347852d09795cbe20184091af94ffe0a686dd06794c8e2db8ba299db165c2cd93c492e325c43479737097e1b74b97872a92e35cdcb988da10d06165430785970b36198c332932304e603d4b78824927fe05344b88ced174616dcb9e891f29e55cfe1f68d78ae7b35e42d08cf8ae6f5cdc9ff573b8b2a2e72b9bcda10c1e5cdcb9d84190cc55cee0a697311b42183c2cb859b0b325cdc33186650e1e09cc07a9433049252bca56806b006a53cc4bc97399a3a16dc6c75737829a1a4436e9735867a5cce137831eae6336843488dab27fe1b740a6833d04de1cac18f972f8e165c9ab96d6df10195c9e34784c099ff36ac6c185a119fd5c3e8f08ce6adbf05740b09162acfb111c5d356778ffe2ae29a9cb332cee2ea2956c2e107491ffe3ff8af09b432e549a992ad0db61b7c2cb859b04ee092430c96df05be0b9c076967d221e197c6d0567d8c320b9c16f86830d1e1a44aaa967d0cbe36840e695f509c62572b6fd3530c32165c2cd827704925b7c32f82e101de5c3cb93572b828a52bc920570f83aa443ab6fd353255a1b6c36f86830c2e1a3c3488da12e2605248e19195039e5b7cafa895ca6a72e5495686db0dbe165c2cd827704925c3c55c93531b423474160865f1a715ca6599837f15e15c3e95686db1aea4ab436d839f074a2e54b9381cf261a56acb875727a55a1b7c34784bf255a1b6c2ca86df1b42106c3478599079e5c9622784bcae471a3c2ca8599010a05246d084bd097e113c1e756df8d061a3c0e984e6a6a74ab436d860f26a6304c3345353a55a0cec36d860f2dbe03c42ec892326a55c8636d82770d06234cb89571f883a) (ReplayFast.packedGroup 6 0x18642cb910d1a1e0c9c64d804f249a0b841ce41b1815e351409c931a818702bc6a287870ece5572057c2f31a56030c66b80e512e204dc0578c2f03624c92061cc13018525c60c58c2e88ff01dc0eb812488830b64a4542f3818619846c140c388fe11046768d0f018634ac129804905e600e461781b1179d11fe0618d2b19da343c01c8049015e0344129844119ae04dc179847f1ad625c41618c57009a0afc3b3859b0b32522c0498075006a30bc07c932a92e30bcc8f245a78e160dea23fc25300920b048f24441a61a030c6958ced1a1e11fc6b582c10c320b7c05780d117861a0c30b860f010201d403680eb277630bc62b81b1011a029c051844102fe35fc6598a1703964f9cb6f8c9b0a962aec3908477065225c42d38d80942f315c6bd861708ee07242328a1688ff11fc03a806d01d65bd40fe447f829233b468780c31a56094c068804905e600e4ae781f91966074c0ea8c9b18ae04bc94a9490836316542cd829505322f9467b41a3aa821d72061c0c312f2335a061c0c318ae30bc04680af19da343c068804905e635ec5e18039026e2a840c58cf729ee09442ef87890eba11fc0d881a31ad511fe059848103e5068e0d081a3034a326c9218cb2818700e46768d0f015e034423f8cf704a20bcc02480c319ae04dc2ef87890ece2f0c617818b222633dc12880ed04e60c0497182bf1ad6349c1948c9b028a50cc4168467071e40ca23fc04d04e602bc5e185950b3600fc1188317052a30bc6aa8197264a510c0978cb3249a326a061c0ed04e602bc8888ced1a1e03441798cf7040e094423f830125c635ac56d8039039a07440618cb3193603f40978329266d11fe6878cf704a2081c14a821885e70fd46a040af99da1dcc01c8d0f00920bcc64d812f15a62c643a080af01a336846bd40af981e343c1798c9b025e2b4c01c80490ee62c643a080d501f611fc15f80d50ee61f9420c840d083635f46bc8d8128ea13342db81a1015e0f6c0688c56981f303c617447f9a1e0bcc64d812f15a600e4024877316321d0407d86830d221a242cb91451afa502c90e8d7908fe51d419481a11ad6068c69580e51ae5451668782f3193604bc569803900921dcc58c87411b1e053407d812f1092046c0d083291ad6068c8eb8d2a9633326c2cb859907ea350458c90391b020ff46bc83ed07de11bc2628c57038a212281cc2770dbe5b9258cc3f50d061a443448597163235f2607cd0f05e6326c0978ad3009200e481c8c0e96330feca058b18a0731d6c04080d50e82350407780f318ae335c0d586709a8316542cb8d411af5303e1798c9b025e03ec3b98c0f034206bc6b94c0f9b1e0462179c75b028a0bcc6b58c0f228a34ac8ed8c2f2072315c0ee82d9019600a409250398eb60bcc6b58c0f228a34ac90383f5028a50cc68780490072035c33881a1025614146be813b2071481e8ed82732e5606840e981dd19ae315c6178b1f0ce1476e2cb8599010203b407a8c571af630bc97a845f08c65cfa8a2c2f31ad605146878049007218642cb859905d2094c8a282e103ba476c9038081018203ac07783ed19ae35ec6bc81372825481e0a282f31ad61864174914505c207748ed8d0f04a6303c02487b3007216542cb923d19ae04dc3a083f5180e482c903523d828a0bcc6b5861905d2451417081dd0401476e06a91d781ca080466b5145a28a038461751459a1e094c60782f31ad6051402487b3007245148ed920b23ae1d02905c2e9028a013c1fa8c071b0209dc36d8089007e5be417851db85e635ac6878049007216542cb91db0e820fd46039207a93e36028edc14523af04dca0e8cd6a28b051403f833d1a1e0bcc6b58145007245146c08c07124204dc09d8cd71afa074c36e812b22de0e928a2c6db1b05303e1798d6b028a343c02480390b2a165c15f8c0f1a56094c1618c5703ba049401480cb0102035407580ef19ae35ec09b87411a8310148968d7d0dbe527a607c2f31ad61d6c60782732a324bba607c2bf08ce0e940d08d4103ba076466b8c5719662c7c244855b2bb10bce0a28d0f06fa0bcc24382c118ae34ac0768c0f08ce0afc1be95bb24d2578a607c82d28650bce68787b3181e34ac12991451af603a417951459b06343c6078d2b04a6051402480390cb6360460391450e82035407280db19ae315c0e88200a28b04dc6098cd6981f303c6c1503995a61d02607c2731a1e012401c865d181e36049ff82571afa04ec3a08da10cc235ea6d0c0e3185d2aee6b586831b06343c30b868f0c3216542cb86db0cb6527c32e8d7b0822107469582df1af211cc2718d7d058213242308aba95a7094c12b8d2b15a636026c7c4c50b2e166426584d11afa47046bc41a38342071462b80ed05b2522c65981a31ae7443c66b49218092095c3a0420598ae06844908671040a04326a0c1d303a235ac2438c569a4f012467b9425040e48f2685c33117462472607cc070cba3602603c3f52e5e0ff45d4d6fb1af12e8e34896f106352e761fa971d22592c7e06f8c2e96375c741798d2a95a719746c14aa1ade25c6c6aa82950322028a490c92115a607645504b19a43a35e2490c9211543326c07d8c7e9243315c6b5808d01ae06844908d590f0a2a84569ccb301fa31fa550c1a10396335cb708c7e95230e0c54f4971890e165c2cc83ed1af211a454883831541)) (q (ReplayFast.packedGroup 6 0x2aec0578bd10fb2234c05a861707a202b423a86190b2e1d846b680b90ba2145c68982e705922b023b0c617015a11d42cb859b0172211c28b89e48173183c33340b58d1e16542cc841319f203cc1e7843d016a4c240d09609097902d60228c3b07fa02e461180db04c202d43b08961828603cc55047619832305c0979670816b036c2098041183602d460c948f0eba1da464d40b59836024413080db07fa03cc02280ad009e254c0a1921501f2305ca258139184a44941378c21183e0b0c10380b526761e843b040b9882602b40208961183602440df80b900ba02cc3ae876919363064027878f184a04e460b40b999f230dc07980b9057e5c1c61082c91856507c60d81bf012230644eec51109a24bc24b0c3d10d06185c347896103963064276847b09a2277205cc0ad0082306c0df809101721d743b48c9b1832013c90a80f9021a305a469c8d301ae036c619865f1845234e2ca8599082e0f3c21e88d30ea21d74a7b8c3319f203cc32f8c23196e02dc65dc1a118fd32de15f82c32dee3082469c5950b32105c1e7843d11a606849848c330cb630f264dc443182d234e469808d1866258667c80f318fd234e46985950b32105c1e7843d0d06165c05a875b1786029461980f30cb6443c100808312c217f263fcbcb03f5234e20b8041057e5bdc63f8d130586234c6974c7f857e5bdc32f8c7f006e30841618c2298ff326c07982bf2dee01146818cb31a0a097c63f96091a2d32ce079910e993703cc02282c30cbe326c8878d209937095463f96091a6131fe1fd95368fb316542cc8cdb08260f3c60e843d006e023406b80a526121d443a681a11ab202d415f87d92dee3324161865f19951f663b487d9008a339c1fe8c6d0886324463f8ccd0272098c2ef4c7f99da339c1fe83d109fa0f6c262939098af168c4f44c13a8820f3a607cb1b13b92f4655d8bd097b31a3c2ca85992dd20f3a5e8c61707a202b423e847513892aee55d8bd117b1301e0568be497b31f2c60e4bd1957602bc0568bcf180e2f64609861719f211d45e88c0e985f01bc1014bd1815e33e425c8c2f02fe30d45e88c32985f02bc67c84b9190632145e8c46317a1304e60384b90d061a3c2714c0f986205fc6404c0799f22f9630b8597177d2f660578bcf19f232dc0568cb508c632d430b80af19f211d425c8cbb0d061a3c2718bd189922d8a5e7cbcb25f2185c2ca860f0b320f3c22d8ba981e62ea25e5c14b28112f1e2998970977f11dc8a04bb997722f1c29c8bd0977314fc2998bca975347bca0449778b2e117c8a0897695772aec05786170d1e1654307859917525bac1e784bd2a5e116a5d9c4670d061a3c2cb914109da47444a6c94d22352ea605680af0c2e165c67c8477228225dc58fc0af0972165c8a0868f0d06138c58c8b1b16c5168e34d86250b452c6e58d84c90996327258dcd8909a2328258cc14325812aee05680af0d06185c347859718da2b4c23b8cdb2282119466c8abb0972337ca1484e309922efa55dcabb18d92b4e67c8abb99c6066460e48d38d0609d4b8e865d11a601bc8e14aa1839607ea4bbc46508d2361a4b2d3a102b513a6341868f009e014c274495992b225942988976916f0ca445b49d793ae2a84299853717712a864eb89d2942f14f429f8bb292e32f644f6853f17c11db62bf8193026207ca057c0af18fd11fe6ac878503e908162cb85990d59034654180a1175d030e0e894ca815f30bc06880c302fe062c6598cd7015e06c60e781fc815f02bc06880c3036205fc659818b19ae08146878d2b1a8a18646b582df05820c8c54742058c32165c2cd94032512073c0e682e3049906c60578d0b1a8903460578d4504be096c6958ba319ed030e61780d1193603ec0618d7b015e351409c80e3021a03ec0238d7b015e351409c80390b2e16643b2876b0ee246a41fa912d07f235e41f784c502360c9c4b58d0e81a302bc348831d018635ec6d08039036202bc6a28139040a315c0228741178603443b585950c1e166c5d1810d001e30bc05182952d5e199a102c0d10ed6013c0578d450272556c0868cb301f211fc92640d181860344102448784ce0bce16b883c840b00e40618d7b036202bc6a281392352012468780af0d22165c886831c83630fd420283f9175235f2061c0af1a8a04e401c86910b2e06c40618cb301fa0c740868ba30eca1dac3b68d2b1ab21edc3e3820518ae011406d91a907ea0cdc360910d1a1e52441618c9b1636301c6c0420581de030c65980fd015e351409c810d0eda1f1c348831d0362165c99f910d1a1e50ac1938d6b19360774102941119ad08160618cb301fa02bc6a28691063a04e408687670f0e2e8c69580e5035207c2061c0af0d220c740618cd7185e25c40578d450272285c62b82f3039e35ac243820485e7285c62b80af0d220c6c5d180c319ae35145508c9b038a4b5419282f31ad52a860799410942f02bc348831b174600fc0618cd71a8a04e40268093039a49348b18c9b01f2363c086867f0eca071c3b88d6b05e6046a4b8c0af1a8a03846858d2a81872c7c0578d45018606c6131825f1b02197c69540c3815e351409c80c303e206d46b581a103621d444b880af123925c60578ba31a8a04e401c86910b2a166c18d82f3066a4cfc3e28009001e03ec8d48c9b180e30bc6c080a3052a5aba179c34f007e) (q (ReplayFast.packedGroup 6 0x39c05a9141081643a422f83cf098a10f445640b5815204fc057940919f250c461d896b1b32039c4a78d8d009600dc2ef878903e606843a087670ea64f4464584c5016a4cac0a280f9024d1d4e4bb8753187625dc3a98c2512ee1d4c34186e7186a50240578cf901521b0c5c885891865278e07e944a92ef18642ca860f0b2e166c127897704c2098c12e82571a4233c468282312de250b24bbc24f0b2e166c6a582550492346a3a9c8d30152037c057940919f2253c3a9896b2936322a4b5d3ef01511d4e054875312d6062c63a496b91a61a0c37389fe8ea7234c34186e712d61d4c642496b91a602a434186e7031627fa469c0a9015e502467c94268cef09dc33b48ad880a12145ac84f690cb55943608864912b039406f8c228ba3012c0248d108173093c41e8c3e816b367ca2e8d8c815302a405a80b90ba121fe65283fd193917465e5820181d6080a05cc0a9016a02e410080af0d0612e4075930d0dce16542cc9441287e1cac0fe81d50e4102d605780b5015202e42e880b5015e02a45e78cf918b6310430b8597182a05fc6228477163e45042308c588ba32f3c67c8c41008221fc62981fd034217440a181491886313c19292d48ba3183c2e8482581fe217a05cc0af016a080405480b9112a105c32e8c4d104a313c2ca85990b9a01043478619097a14b4a1f887f18a60b8cb7b8c4b05820c8c54d85a3153121fe0fe81d3039e5bd443f8c2e912b209434885970db20bcea6f831c817302bc20b85950b320f3c30b860f01720bcc05780a90172105c2ca8599079e1a0c30b868f097a150c456928903aa07443908894915b16540578201015202e42cc8417079e1a3c25e854301d6013402086172aca02243938143112b278c2398bb28173196c10040a9840202d4057868f188e02a432e8825017233e44bb84bc904b1b6cb8840b9815e080405a8c4718da333409c8cdb007216542cc80a9082e0f3c21e8ccb01d2097c05c95650db2337c2028c1d11a625ac66480490e822f0c3b380a7001e043a05ccccd19b631b409c85990b2a105c1e786170c1e09ac1388cc9198e02e466f82f38972116a05cc049199603a46368039080a234c41240a98172198420980ef19f20bcc663868f2e1a31b425e8ad301511d4e3618b908173339c66d840718da307407180b90ea604e409d8ccd0c72337a3a9c2f3198e121c66482070092339c12e803b00821d043b38753261e32a23a9c487199203b4026859b0b32024c9268035192203e499b83290882334a179cce70c1e1d4c1798ba30ccd0bce673875319b616542cd826f04620c5c636889519be04ec01c8cd1052a101c30c860f183a0ae40718197264a24841798cc88ea70134020868f082633e4077875304de02240a684bc8ea7165c4ac8cd907fa307401b8595199a1d4c14a971b2262332c66480e118da2b4c09c81110ece24823a9cccd04c6165c4ac8cd907fa012c2ca859908260f3c21e8c1d18da2e8c5698139199603844564201816a080467440a98b2a16641e7843d183a0104550876b0ea61e4c05580a901c2004466595570c723332550cc6d009a18643078597088655746488ccd2df6051c9f6912509fa266a4bbc4130cbe234c60e8ccb01c216542cc83cf087a40e46368ccd15a604e498e80aa91a716542cd82952d5e5c32100c0af00821a0c1008aa111a6145c20b897691a702bc347820111a62a8602086830c2e1a3c30c84b917b22aec5508c7f009a07440e688850a461c6c5d991f522c52aee30b860f276d2a866208c5f03323052100c0af0402052c606889492b311bc8a0489589722f6430b860f08b52216347869103a207340854201815e08044ac868f11a616542cc8417079e010434188950dca5c848d7888492b3256428b49e381d61a0c347859721d2139c0e8941092b32564057420193c608044acc68f11a733e425e420193c603cc67c8c7f13c601042cb845f2282104c67c93fd01e6080481c814b03422564b6b804f009a01446218c41189e234c625495993c6165c22f91410d061a3ca598aa118c908060a580f30d06185c347860f0cca148c4ac8b510dc652cc1008c6492b3165c026805118b2318c62f8c4b0b6e2562100c6830d1e0804550c1d109d9278e30b860f13c612e422d8bd893c7010434194410a2e25de44a86e502925c840368202912b183cb8e86688a2f183c33140b5815e02d428b80af13c625da43fc6830d1e1a44344806d243521ee43f8895065a21ea4f1c0af19f22ea24d1c38308cd234e19392d48cff04bc33f484788be156c521484588be156c88d47d988d230c228bc59708be45042348cd8816b2aec05780b50a2e336460385950b32336420583cf087a1a3c67c8c1d2612071464896fb0979145e05785950b32145c2098cf901e60f3c21e87d9186232ec98447d98b2a166420983cf0ec3165c2e9c48f2281145e05680af0c2e165c5df80ad0c2e165423a89e30c2e02b423a8595015e145c20b868f0b2e174c2fe87610286052c4228c0e8ec302bc20b8595110a16641e785cd0c2e19dc9dc97190a5a315a2e9c0ad0c3209d41358d2d1a220b8416189a28ba344fc3334517815a2f946408d8d0b2a16646098c310072145c2038617015a11d406e80450b2a183c2cb843d08b653dc25c89e513c61d446c485d30276177a28bc0ad0c2e165c5df8d86816b) (ReplayFast.packedGroup 6 0x197c61d804d0b2e02bc6158341034e21f4596897f22c616dc09182051861120e3ca946c80bf0174030805e846f11bc0f6c5970b325432057c1dd05b2032a02fc05f023102a61d583d480d308dc08b405f8eee1fa41ea40438152010c44a80a900d204dc057805f0972120c9f981f103da02bc02f84b901522f6421e8069186e234c65f8041090a328c027924d0366317a242c1af01510976127826104c609742428d2083db1fe40f64483815202bc02f84b90f0e4fcc057805f00d202a425c8bd9087a02ac0f680af00be12e4054857f186d07b605480af00be12e49f98043112a01a409b94bb015202bc02f84b927e601a409b943481572f0c3b396e7014901a602180af00be12e45ec843d082a02a42cb8c8718e6039403491412df6117c634857f035e04c42478c8303ea1bac2414069815e017c30784b917b2185c640845b0152010c057805f18e6039425c8bd9087a16542cd93f3182e01a4645903918ea04f43fa81f70f0e2f0c055829505325abc6374069815e017c60b8037015212e49f9804b008631cc0728bd9087a18642cb826107fa16fc63a8ced00d231c407785b705c23104a7b82c30ea21d3456685df1ab207b433845bf87fa010c057805f18e6098460b8037015212e49f9804b01ca321c09e857f23b901a602180af00be31cc60b80a909724fcc20a80410c32183c2cb814d224a31c42db8069188201345f793ed04de31bc14c899a80d302bc02f8415029a01048928c710b6e305c05484b927e6010c6398bd9087a18642cb80ad29ee0b0c170875111861e74044933b04de081c6374043815e017c25c8bd9082a010430b860f08b603d432f85d319161d3c640804304c6095c63a94bf18e1010e05485d3015e017c0218c75027a305c06f80370c1e12e45ec861708b6197c645886500d2012c1fe91dc808702a4057805f0ba6305c06f8037082a183c25c8bd90c2e116c32f8c8b01ea01a421e80410c722d44620804f0086014ca7b8c6919021d4409885be8ba702bc02f80a90d22174c06f80d9182a18e43b0cba30639174e054813700d24c742e9474f815e017c30784b917b2185c3b0845a8ba7183c057805f09722f6430b845b0b2e25ac4a7874f0ba630c23a7c96b129e248405481370e9e02bc02f84150c1e12e45ec861708b6197c034843d0082234ca7b80a50116001c007944b28c621fc02796fb22c6040465a487f8b2e21fc4ac8c4292d71d3c057805f0c1e12e45ec861708b6197c034843d0152010461d88d329ee330c631804d249a518c652494f809602a409b803900d20ff444989218c1e02bc02f84b917b2185c22d80f5082a0104131825d04ae248461294bf18412486057805f0c1e12e45ec861708b6197c034843d015253dc8d382952e3630fc2438c488e9f02bc02f860f09722f6430b845b0cbe01a421e80a9190e30dc6d2894f026e037c6c5804b07fa1d3ca7b80a5234e317c0078295090e512cb8d8c3e8e9f02bc02f84b9015230dc06f8c87026e2194034874e90cb02bc02f84b917b210f405487f50ff230dc06f894f1b1624844328cbe929f02bc02f84b9186e183c5ec861708b601a421e84150b2e45044ac96fb08be317c65181c52611248605480af00be12e43fc8c3701be183c5ec861708b6197c6d287f5026e00e4034843d07fa253c62f94f70ea22f0ca58892104c634646768d48929f02bc02f84b90c1e2f6430b845b0cbe1fe46d28c370fea02a4020804d090e493468c93e11945234e06f8865a6524b2c4bb47f98afe02a23fac0af00be12e4054857f190d1d4e1fc91a88b470ff48d4411182221d9ca5d4069815e017c25c93f30151017e05480af0b2a1664a048cf900be105c1e7843d0b4609d403480b510ca32140c58c348b4702bc02f940919f2168cb8997108b4702a4057940919f216542cc805f082e50fc2e6852d0ea6321461a818b284e27ec2d18a008ea702bca048cf900be105c05485950b320f3c21e869100d202d44328271063902d6619818b190501a6a04805f0b9a14b403485a3015202bca048cf90b2a509c4fd4069815202bca048cf90b2a166402f8417287e509c500405f8ea601a402f8d9f04ae33b468b405f80d202d412b8753015e502467c80a90fea344c2c4805e8feb33b43a945d198f25bc44b68c6e890b18642ca860f0b365c2c6774441a1e2514202fc06300be093c2ca859b19da31c46108c3f04620a540c58440816b01a4031805f049e1d4c057940919f202a42ca859b2862322c05a8231062e0a546b1818d1876110699294ba824f03b422040b599da30fa034c069186a01a405480af281233e44a7944d190a364c0738753016a174401c87410ece367c6c494b10f12234c0c59333265607cc65080f90342490205ac8d3015202bca048cf900d2364c073894f0b2a165c2cc91410816117c1e7843d289a32142428c3512d6062c3fa888b0bbd01a64698753015e502467c894f00d2174405a80a9027e049c4b593d10ff2132464047f98ba204fc4b58b1727a227f40c584c918611d8e3b187f9091525de0bc94d292d700e401b8c168ba333b42e8480582ee278a093c0af19f2223c0544069815e502467c80a90b2a165c2cc9141081643a422f83cf098a10f4469888f027e13dc45688051866320c01b818b111601a205ac0a9027e02bca048cf90b2a165c2cc8d992862)))) (q (q (ReplayFast.packedGroup 6 0x51a42ab845d077e128c43288412afe252a38ac69b244900860108055008251a40fd83310e62010402a946900ee0074094871500820154a3481fb077e03248f881e48e2b010402a946903f600fc1ca845d10ca340468f402180aa0104a34871503f6008403d83ef08ba0efc80987318e6224fc2af889e8e63155c2b888a088bb20f422e893e8e2b1cc4422804100f6008402a94692bce0fac35a859703f61aac43090d110a61c548ae838f0706155c41e88a111da128c9bf485380aa0104a34886121fe07ec49f8855127a128c432894b2aa649bc474471580aa1efc11986b50b2e07ec38a883d8aae158c4a8471583f61aac43387bd10b20c0c38a832a8e630154020946903f6233c2ab88d48c7301dc03c833c80ab18e402a88f28c731cc431c886511fd18e637f89150c72173c2e6873110b620f444481fb10a623641968b2c9113015403b804100f64afc286885d897e128c2a5483d80ee010403d84c3107a143495f895690b7245448181fb0ab6232c429832d11c918e6398891503f618e4468832d11d6214e18395928c73219431c47599e6a439a31cc915120607ec31c89188e6307ec287821b00ee01ec37f891510aa222428684a109de1a640fd869f112a1b1442d8853237a434439889630b2e1af446a832d24de23b2398c1fb22fa1d6442e856b06fa0f441198731114122562e685cf257e258a444c1fb0082158c8fc893e90ab15440fd46ff8b66242231cc69f00821a5c94988670fc21b148a584ef097e128c250845d8aa224f202ac1fb0e26222439586390b9a00fc87186ff00aa242401f804119fe117447f405580aa07ea37fc04129f518e60fd804100f201ec68094fb0c7224d42b3895b08ba55946d54639807e438c444804129f6225431c86970d3e1bfc36284ef11851bfe34b88550e721bfc296888e918701042618543043522564b3855b1271222603b804100f61524444488f80ee010403d888989864d8c26045b3807e010431885b288bb150c22e911e90cb128c0208864907b01dc020807b098643ac28647d98e5247620fdc91f03f61a143ec41fb907a07ec03b804100f612fc2869607112d21962a284c0907b1acc3ecc1fb2872225a0fdc01d003606840fd816b072e20b400d801d034207ec3ec816a83f701dc03a81a103f620f437e8865072e220446f815306de417c680837a90cb20b44818077008201ec93d850d10ca221625184be90cb01dc03d850d00ea06840fd886503d6154c4ad893d09e621fe7818e1702fe3ec2432c553111120f6481807700ea06840fd801d0036246444081eb107a15142a488ff02da23cc0aa8df70142211668088a8907b220403b807503f6007400d80410982128c47f816d0a661e023fcc1bb1cfd1fd634284c08fb301dc020807b256a1a1435d850d097d1e5e34984be8f033c14af58fb28e9f190c15b474d9ba23bec0bc8ee68e63032498a95548dd71aec1ef46398c4a18b445845f78d2e4e622e9c62d16c116fe34c85f6877f0efc4948557125d0efe2ad856d127d086e02a89510ab624b2053c3ed09d9015e394870c80ab15442b3892e801b038414c821b0f2e1e443eb8751077e004c053400b88165a82004c055001a002c004800700ae065c3989376848f033c016802b012a025c899824707d9121e077840d08de51bc1f64485806e0114a0c41bd837a517a1a0d2b9048908de55c820787122a7a030c0610085069e8f784be815f14e45fa406187725c9a02fc08b00be0184071801919b603849d48d2e80c303548f7805f01c2035c00c8c47199608dc00c865f090e13f46738cd9009a324420c80d500860ee4341868f0b2a165c27684d117da25148f08b511745017e030805f1862306400c8c1d0d061a3c2cb8599015e139c20783ed034e305406d93a91845069e0298019183a166c2cc81d5110a03140648c2b006a01e441e8c210652231a057c6830c2e1a4434485970b3208141f9921d186611dc8ca8087081e075441e8c3518563084265858106522c02030c05f1862006460e80d50d061a3c030960909cd018634186910d12165c40e921c80bf306402186830d1e0f441d58c1701f6134427680af034e018460a81c508d2017a030c4d100860eac00c8c1d00ba018406a93b52462117c02f83d5038e1fb4615877b05ba046c6108327221e30920d3c0af09a2010c1d586830d1e1a4460d95f50376017c524854f148d02be268804307560f4400c8c1d0d061a3c34881a100be1f6460a81d5039a1c84afa884508cd022ea2980428033018406f80d9112a223c60a865f090e30ec6108237186216dc00c8c19008608dc61883ab182e06bc26894e31091006606f8895111e197c61d80d9182a121c6108237186216dc045804d249a0062045c0430b2a165c01f896f0b42307a00cc0df1836225406c8c15090e3084447865f187608dc61885b701aa010c34186190d2216542cb83412de2307c2d08019015e30ac1b38b2d0e42268c58a401981be225406c8c15090e308460f82070086223c32f8c3b182e03f40bb8237186216dc1d5805700c200f4014808b090a30ac0d380190e661fb43c0948d07b215840ad44858d220774920831c8683306c60b8177090e308432f8c3b0c321a446148365090a00a41a08c2b03ba49045d183188683165c1a081a7165a25fc2db80c503da30c2242c4871842) (q (ReplayFast.packedGroup 6 0x179c7a093a52bc21b8c3708419029a06aa33ec67d0689328ea8c8b909943055c29c8908993b108cb5a85352291326e13295dc990f055c4f54c85892a5012641c11d21e2531a63fc5c12219007631583710a82007486e4c718de25992631c97f076d317e0a8969c98b717c43314c598be24a825fbc22926d51ea63d482a28c7b18f41428373045e0aea0dcc1b902660c944a5944f224521960a281d310c924fe4eb893f17ed315e09a813b1dbd006e00d8cfa97df006c5f74c5380365b7a627c01b2de9313600d96d69897006c86c4c4980365b12622c01b2be5310e00d94f2987f006cac84c3780365b5261ac01b2af130ce00d93aa9857006c98b4c2580364ac2610c01b2c15306600d95a8982b006c8804c13803655da607c01b2279301e00d95f697db006cb224be5803657e25ecc01b2bad2f4600d959a979f006c9d64bcb803645ca5dfc01b2b052ece00d95729753006c9d74b61803655ea4a9c01b12a52d6600d951696a3006ca944b1f8036547258bc01b16a12c5600d910295a7006c9f34ac180364fb255dc01b26bd2a8600d92669537006c93248638036218a54cc01b2a71292600d90f8943f006c9744a1780364b12500c01b242d27fe00d916893fb006c90c49fb8036486a4f1c01b22cd22ae00d88aa8f1f006c3c749a3803646024cdc01b22d925fe00d918883ff006c0ff4977803644924b7c01b223100d600d80348113006c044496d8df61be40b7496b803618dc9af4967a21a0b824b1c133255e0bd24adc09b0875256634d919c92af1bdcb20485185161bec8d982e705be024c04b865710a21a44a894951824207924a7c68f0d0a1a2cb34494b8266045a3a9c04b0ea501e620280788b5f16bc98f40ab81be02aa3b6c0df0ed9251601d96888e931a6c3a448eb813223aa103c391040d24fe2998a16908f1c4c42344918852124245dc37f2bf91bfe07788ba81530fdc0544435886a1bfa020c40f0081002614e8008907b1c9441e493d87325692255c4ab2cf519c606b8670927307349da493587fa48fa3a4c6ed0e9124be35791be925b1af49c94929807a52823d1c2570f45248600d841d04ea22aa48fd4970b0a359446143bd887e0ef43a880a5000e004c00f475381ce1d4a48cc1c5025e03ec26888cb284501e62c08078922b245480f81c91d4d24560da81b31d89243e4878a3d0aba2dc2487c55f0ab628b2484c36f23d1240e8d6922090430dbc41048ff8942140425e48f38c2611d2473c32d11cd23c62a0922091db014c02784a92a6123ae00d828f2a3523a602183b929f516be00d910d0d6a179c9ed85af22612396080938f248d0ac615882a908e1237e0bb955a91b3236472f83fb1cb123661fc84051cb517ae2f5866491ab4844066849b012a547a468c45f108e290c2a78a52919f006c87d48cb8ebe1fa4059801307a9231e1d583f70781231601b80e30e85230e0d981f2918300dc06b8736917711bc06648b9a41e4eca457c4a10d6e22ba45ac6fb060e4e8a458c01b0d7a0fa42e58d9d2d62090c8c09217024613b2454c6d10b59229e06f8976914b00e401b8dc691470b1c161906491433ad475682c11d85227e44f8c0b0a7a284244fc53b0a82280a28ac6370566085c28a48979e7e062c7254895805a00c40b9488f81de3352444c0db01c23702440c643050e0ada43eca55143e0e0c513486f828a18fa432c63f25dd216e0ec9242907f04d408c46ff851a031c04e463986ea43da10dc01b01122d4413a86e28357006c07a910316a21b8a03dc6310be216c203cc13b0996071427b883f109101de00d804f23d901d606e8463016d010626d931900620fba01fc17f2ab500861929450803f00f421f83ff24a1006e00d80211176237c00f885b0c71007e463807b0dfe00fc19083692d0a1c5a00dc0410036247a00ec7a710d21c1200dc3072b26215403b801d024a01d401f90f703f2006c01080cb060e564c03c801f048a0dcc45d88a91102231c44b87bf0436243c05082351b6a38240d58de690ab0e6441645b384f60dac7dd873f0e2d0efe30f845880f701ec48c421b80f6010448f88f30e4e0efa03dc21b10aa01ec39185b280f7215492f886510aa4b8403c807b2a3217f2432c02106f25c1441e42cb84fe0b2a42dd51910ab010448f4853846a0f4a306c6f10c1920f631986648e6305fc7df45b38e16223a020c5b306d201022d9c7310b66193441e821b06ea237cb3988c68b6716cc020c04104362462035c63300d516ce02085b3123120f602089188f93147c0b945b386d21cc4326837906ea229c13f93831149086e319928100d71ca43874057870e20f2020c041004216cc035821b00ae228a10dc041043616cc035862b0c9a214c45888f104f60db43e44853808216cc03588a90d3621bc429837110f9214e34d886f100e21848689183118901ae01f90f706d2008448488bb100e21848689183118d010601f804106e643da020c63700d6237c0209275043618ac01089091a9e22ea035c6fd007e01041b4963906424a04349806b0dba12fa41ec27f2d6d086e479804129f620f410d47c9870e1f2202bc8c1117222d434d8056908b0db43e4483d8082519a398c0211175117609481e4877f18d403540578d56453202ac63300ad0086010890900aa010428941fb8d6a179c37040218042240c0fd804100aa) (ReplayFast.packedGroup 6 0x115a56fc4b908b105c60b88adf19ba15f46728c9f19c134562ab854d13f12b7e2c28adf0b06365464fc6f90dea12e42a58bcd8c36184422c4b3b828e143256fc5850afe365a0b8d44115be05c459d8bcd0df21bdc345861b0c221bd439586670bce25342398c5da1d212fa5e6c6f70d02186c37a872b0cba1b9c3c7804d08ee2ef259dcadf0df21bdc30d8b3b129905c60b88adf0df21bdc30d8581129a368c59dc47715ef052c1004adf82e21be437a8af715be2cec2a5843d098a16046d184db097236446c2846128fd2b7e56b913f0dea1bdc3958adf15ae1a2c34096c70df2186c3088bcd16ca199c27185e7189a45041f693bb18b9321e2a8855b2cb22f2262ec54b238d2f3630886670d161a0420e841109c52d9637b86110dea1cac36c866695ef1a0434584e70dee184437a8af70e561b645a0d3a90ccd2bde345868109ce05c459d8af723dd2cee2be8da895ef1be430d86110dea152c25c93ba95bf186c23b80eb04062b5e34586810286052c2734aa38aa659820b8cc5d15ee07440b88c5d15ee073465c81d103aa35bc37c86f70c3646545518ad715be2c2c0ab89b495bf1bdc1bf8ab895af2a8c64f86f90dee1a2c37d8adf16820ca4192834b1a2a4a2c6a34aa38df21bec2a88b3b15ae0e345514b3b87060e1c54a4af798ba1be430d86fb08ee36ac0e581d3197235bc5b28b3b0aa22bdc1c18b3696771be437b86fb179a321c59d4dff8a9e156c5c54dab8c3611dc0b8c17116cb153c2ad86f70df22e2a0b8c6f902e215445b241718dee2ef434081712cf9317637c86f70d161a0430d8a471bfe139c64f814b299611dc62e8847038a36aa6ffc143024a040465c94cb0df21bdc30d847718ba211c0df8dab91a229126d2c60f0c2e1162670c58119c136862319493269202a23a8c0e30e6e177c6ac8751298e12040524d9f8dee0e826c9cd931b3e098412990549b3f364c822825720d5364e12a826304be41326c7d01d118d1ee613195ec899b1334a3a87b907b53626133824486c70d8c01a484f8e9a06444274d87878e00d26bec181030a371a3a6d1df0e99003e161800e941b05e40bb8de093e306a43fc491988d224623fcc9f1037e1fe24f8ce8d038a3d7a4d7c3f908c224624d2c46508c23b221dec3ff07791cc63988e3890f7269c6be887b12ea1ca43928d8690f7272c43d8d890c6601ac18891fd238a26764e3854d139121ee3438d7d1b1221ec9ea8a0e90f718cc38783691afa0c1c181871310f626bc15086ab133a2e4413e938325be191432589a50abe28344f38557131e22c44f849af935e15448e289ac9b131ca43928d89134d27b62a889ec9b17270c29789c8941f26d41508a0e9b1335f46c3c2a113a1360e1e280349b030afc1ce4d7f934e0dfc4d04d7d860e26da6bdc1732d0e00d2615c7271855329635a8ca4919f052407988ce9af3270c29d89ca943f483450f484584fa21126b9d0ff21a20c141c193729adb18b4b5c4d6ba2ca460a6aac72512e92fbe0268bee904b101441243d788c653949a483d69a9f024c04c82e29a9700e4a1b45ab8b56549ca4c4bdb827e2f6a469c43d11a53526189939a8eaf0fdc1d5846329120f5c3f6875685af0b5c90f4d458412014420b85ab22620ab44cd94a69a8303eca074d319dd23eb40c58dfe9a5f08441244a8986fe26d2541c713150a2a0c54349ef93de158c4fb4a85950a15442ab8a80950b2a242a68a849a5b15149174b49aa1e12fa5a0cb410a9a2d22685c17f02f23bf25fcc0ed011105660ac89892d06289a0acc159137e05545a1415982a605644fb4a4f948e293c52a8beb0aca2fe2680c05104d60222541c56315052f8ea34800b115d293e5f1962f149d2f8e2b5964890fb52142b5857313bd1cfe39f8e11200a065c77e473f9a16063468043898e7e20d21c0c87d07120e0214ec29d14a716845384a4d8d6e05c2306c36b0c190e061c08b12948f291c2af85590aa62f8a523ca4714a615345264a478aae1544523438187022d3a695c5850b06431a693cd27169e2c4c1bf8ad09a4f349c552838d15b1349e1c38383152d348688482149a3f1aac1954bc58aba15645e24d1b947e291452a8555149928fe9f2855f0ab6155c51f494da3a22532520c50b0111211e42385510abe290268cd4ad295e05ca68bd6ff12bb0b0c008494d929a25745fc460d84fa18bc3064d1385b648443104d11860e0dd4a8348e991d25452687c51f02d9342eb598f329a0b0c241184c4584fe0e1c1a3482b86ea58ca362c437188916e61dc8042898f1a8c41587e1257a16e426386c486c30c3c0ae83609a0719249f44d019dfa06446e94cfb9dea06446e54cf9832e3832678ccf1048933de1e18509097d33c6134826b0dc5338e00584be8b3b15142ce4cdf8e8e13442de423b802e08ea66ad13119aa443266bc27104ee0c72479c49505f60304479866897c3155c2a88be099ab1784b284839a21612f23d8c5011721089e14182268023036c3da87b10f22356441c80110161244e140891299a709cc13782b297af03c4155937a952300dc07091a892970c940fa8bd712951b1eaf18a91151d06de07f81b702b501a601c813701ca1cda007c2530d8e1d74058800f002201a2661c1ad064a047265fc465016d32ee06b95db0ce132de0f084b703bd32d61368318995310342379522994b))) (q (ReplayFast.packedGroup 6 0x6647704e79830e060c6e34e619cc245947804e619e9e062c0c78e609b8339e46e0817f1d2537f60c18dfc9f673ecc0d481af1ecd3ece7d981bb1ef53bae7758fb503763df2782c0ef248d3bae0d48eea986f3c1461b4ecb9d96430229acaad0a6a2ada8f6c54b23d3128c29551e1836606bc7454ecda4023fe24d2c9a51d99400e635833c832b400c0ca8f08a007063c80151df81be02928e1d6dd2c3d3a967528469204d2a461fe8a90a28b3df40e28ea69fdf344c5cb4f4981c2038c8404897912e4042737ce6f029a0c6a737d735063528367a48a0d1fde3bc26dbce6f1b6d3f5e0c8818d1bc13ebe0a591c29ed33da4ad881af22cd3da67b481b3035e063c7354f69ab5a0664ad74ecb88d23b2a775c1af1ed139a69a781de9c033f5c7ae817f1cd137666ec8eeb1c023eba6ecd1451c0205e46ec5145a28a3c028eec36b06de29da8ebd6a9202146565a8831e832b065479f500383364042297c52f16bd3fae0c58e38801f3fe475390031efa003c7f550fd82c2405e18680349c17382c80b5003a0063df41938fea9b8b083c1224c4782ee06347e34857ae12311a0bec8570f0205f40c98dc49cdf0394737445b8c862b7c22d4dfd8332066c6fe504d82fe06047254fef8316381a7e8c64305060ada7c7c329064e424a7aacf9f1f0e0c8c7c74ef785b243f24ebc93f13ad35f6039806f0a19264634a83110dc5086e076821a8f0335f43c048a38bde0222450c8a31142465483b4985abe20dea4becf551cc205fc7e845f78bee25f431689908bef263c4c48987130a17dc4c8435186a20a44147904c9c17393c0c58f429b9b382c8eb8dcd03223c92705cfef1c16065c77b51db9f062b8a664c1331991475e0c5818d1c59386e0ec9486877f18541df4d2fa21a34bc18e4ddf9bbe386a8e8c5cb2aa2084488b4e0182ee062c70051bf8522033a89ed13d1cf146ce4e48531139546b6682831a9b07266c6c18c6286c74f0c1b08362a34f0a4401a4d059a0a0c828cec34f06f54656164904aa3131bdc2d695cd073205b28c0c147021545ce5a8831a99b31a8c3508b7899930c9c0074b038b2e333466c8c91199213f42688327160545b6184831ca28f012c0238f769bbb364c7c085de855f0abc8a34d7d90ae3bbc0bc8ddc909f3c040cb8e148e9b213c3a68d7d2c1e3b827b5c9811e7b28841b78a3a9c9328840f58b28802b1d9c00a4ddf9bbe39240c58f3c990306340c88dd898d7021c98842198086320463a813d12510056888810f002a03ec10c8f6a8f971f2c60e8c6b182e05dc60d516984ea2fe28b3cdf503163b7a8b2ce15033240aa8b1c26d17f1228e45188a09e9f37640c98f549cbb062c0c78e5c93af275c4e4493f927e14fc7a745e9894655d491485e8a18f16b41a7965ea01f183ca1d4f05804605aa70cc61325210676863900f1c32371c0ce8f04a18f431c0c8818d032a3772863d5bf031e064c6e84e19833656cc70c500f9c1e56cc77d4f078732079270dd00f1e0e065c70d4ed79dae431a8b0c40f07e145361549278a29310541e7514582fe385266dd3872ccd1d5e02184fd188e336c66c87571839116e321845aa27b062c0c78dc09b0f52e40f24223a492088c6c3452f8a5e2e2289dc6132bbd318e6318034a2671b64a6a512da2764ca2889c1472971201609b88049d57012c02480451d55375601c803d006e3752719ce332225431e8638ecf02663be27d0c04b008e3e82892c24f0496364a88dc3ef08e5446602480471ed938ce0728e32a22738cc07480e11c29442e55a837f165d372601c803b006e3722828cff1038e3dba7c5c02d2b8534d61ac86949a4b11e4207910899df5c3cb868a70853b010c1598c231a4a34d414e8cee9f073e0c8468f99064e41827c1d0511f160c8c7c15051864a0ca48285053864a0ca48294fe3864a0ca47f14e81808e3a0273ec1b31cf9442623b910388f210c41f74f81808e3e02880d387247543ee1918f6c9daf04dc76b476d835e1db27c0c04b00923e02740c049008a3a0287cc05104ce0222878cb510215224e01c8892a1bb0f94aa850d9811a525a863c139026e04bc7b84d399a7a34e434a4d81a98e4bd40d08d80a0d70ffc1e04bf9809a2fe282fc05101113a7ea99839c93bb06ec4ee4e9784da09cc1904e319bd238c42688d409c673a5c06f80e71c653a5e70580e31fe536de6db8e9701ae382a6decdbd1d3e038c06e8db29d3f385406b8e9e9b7b037c07380d91b794156110831ca09b25fc260810b1b053b5e09e81311dad41161cd81e4a07308c418e4111826e044280ec26d04e60c726dbc0df01b236da222d16108893ec65b7856917113d3e5ab85351701178e20b83ad0016178c1f64f4186120c2c5a88bd1076d3cd60e984ec9d93097c7644bb38dee54ac5d94edd94da15345354da9826e36a2764c139267a0cda177d2af05dd3ad6029840b01113ab6697910d063d16e697285b9269907c609b81f09b5701446d54a538532294a737c0db01c236ca72fc0fb023539661d984c09c1b0514a5c4dab96a200d4104831e9b5304ec0978f788fff02cc6ac87fe9b2f04c409f8edc9b2b10241fe8f4e9b23166c30786911b0b54fc18e45a38096168a003cbc3000e028a6b7c2c1058e39ba6a3c1d9231506e607f81b899c30eb401a4cdd86fa0c8c1728a8e993f1b1c55c44578c6a) (q (ReplayFast.packedGroup 6 0x3ed25e9d10317a654f2881c4772a7a179c8814207840e1b1c51e535ba9864fe29a1c4171a014cfeaf3872aa67b1bfc01694ec9fff0fec7ff533b8daa1a5299bc6150ccd40be2c0902ea15306ec0e08f74836f06dc9d0948ea06f42a45bf855516e1409ea53903697d72f2c18d4bd3882211e252aca3f17d629542b78bd29acb35942444bbb8c4a5842513cb3517760cb4579438187022d3c513838f15b13ffe20490269d673acc7fa8ea11ffe3de46648fe8a667002cb0b90e8a6571a043735037801611ea7aec195206e06347ae53258d9a1a52759d32501ca036475953259fea036c75047ff81b21ffa85dd0bb0b0615ec80d50bba17615fc80c5323882610341db4dc584d23712957c289255d4c7630a82e0a6374dbc9fc86668577502415d50318d521aac5804b33966640c298bc5572de50aeeb1982baa623153459350c18706269a542d0c1150929f6144911e9333266431688450c962eac2a089e0933329f42a08998a6132dd45ca856d26ae2d9a97dd22916ad488619d9220a3bb4bec8ee8a6306e22cc297dc9b7132e0db44e952f986760ce497850c5a21a082c1728292a06340c42c18585218940c6818858120554bd662686e0a5e3126424b8088a5db021497d52eb84da54fa8d0ca9f26b62ada854c55b0aae2d8a814c2830069403613091a89ea314fc29e8b5e85770aec6dac4a309792f8637c91a0966715ec2bf857d20512a1681b85832195291e5c98a6f06e2272a15dc9331b6a40345998be1129a291c37d89ed06e22a14ad582850c6e057415d8225184936d65a68bf39b6a42a2599c93316662f865f08bf30a9a3d42860c57b0afe40d2854cb890a66274a599c93321522ccc2a88b26a15336d4860900da152160c80650c186de27541b78b829b6b14fc29889c8969b43044e5498fa5962e424c6cdb51699262e4c5898f0b9e2632974c0ef10214b8630986689e6b3cd439052d585e6130223ac48f08ea40f2965cae705422ca2962c0ef08964f5c06752a58d2e47aa8b3cbcd2b9943c68788d82a0ab0c2482a513d8a9612e4a7d4f7ba2ce3dea860cb810a722e4a790c9a319093a8e89e8ea29e2f2d3c1508b129d1f59f45938ae5065a2e1a73acf471f9a05fc7294dbb98062d2c1968b0c9b6b4a946054a8d977602845464d6f9ade36ec16082c71b6936ee8608dba9adf35bc0bf8e7505820b1c7474e759d220b0c7db4d6f9ade3c5c1618e749cf739ec1618f20815f201c05751a795f2159c582436782165ab48d3836691ab03bc46a52c18caa1882297c52f0a6214ec5aa52bd883a10643334e8b9d160b0c7c3423d85ca090c11e923aa563107420c866aa55f08f41704d8d8086100c1fb8d8c89d7173c27552a5865a2c4294ac6350cd14a4610d8bef0cd111d6a898474a503268c23b527985f20bec044526784fe32827f8c2fd05fe022214cc2991fe149963159258a4bb5704239525183ca0d3c0ef524d889619a291fcb4d159e53fc588523da07a1b64377c6350ddd48be64286131ca9488619c8088a43b00acb37434982a20d2290dd20928ed4866a2b8b948437013410d40a78b8e029a4d2c9a516cd485eb6d857d0afe40ba876d52f03c90e161c295b0837f06fc74e4abf957a2afa757d0ed05820b1c75743d787f20f5a7e4cf4b1cae05fc7e747318e623cb2727cfc91c9e05fc7a1521597a2520a4ddc9eb13ce26ec19689a8a3c309dca6d4c9f8d8e5ca464f51458122247a87ec3ab07ee0f627b6ce7f05863db27f5cfeb1e5939f61088cf093e31f8c1ec47f993e21fe40d78e7c9dc33504744c7710f0a5b82522c1a103f9290e3c287870ee22f0ca528118940747848a2498791a2261a4c1c98313d6157c4f049f7940627842b489f69407154c2ae89de91a32344501856b13ed23462a9855f13f1211e4688a43108e2912461c0d911850ef607183bc923f039c48f4c4f83aa313a2dfc6a10b7d3a0e74195b49cbf4a2c7704d9782ba43f24f8c15113e12f162af8bc48f93026c3e44cf7894a33da652c633194932fe06e8cbe998704c466145af80a216ba460c0451181312e0979342984304bc72f4431886251125f2c1371b2d16ae13885aa91cb075c4724aa3ada6312a255c431095527fe1ac89fe93df00bc5f241ab883206aa00fc0e3003d264e35e8c20931332244f78ce4930f261c4c9855113110e160d781b31d1108de52188471545081e11b8207070a2cca906c1e52b2e040401a520b972a2d9c2b38b809b17362c4e552078afe272a8fac6bb0e420774a4151f1912a0fb253cc0db14f202da8b2d0791f120c948364f8589ba07926f1cde303323b3a6ffc6fb06a6314c34a4ac99b66066473642999c220a647ef4ac39bfe3e1255ecac30ab6154455e4ac39592153c5614ea79d4e45944f5855113bd45962a7855b13f13e163658b709d4f280c4f0856713ed003e7fc8ea701b6003a0dbc091036d0c8e19283231f0924661fe8918a1830b0c7144f5197c2300272ec61f042a268a6f8d4a3075a1fd2541ca83150a2a325fec053006a25fc1d684c081571d9c22180ab1be11e0672e878092bf257c92e8bfd1805179600585e521d13d3e2cc85970c2e4a9268acbbb1762158c5d749ef831e05dc66049ed93da280c68a89f493db27bc68a89ec9dc34c7c1268309063139e62a68a6c8f03375c0c98f5082fb1e040be8e791bee) (ReplayFast.packedGroup 6 0x15b45d5441f982a457a113c9cb12b2089c20f85e9873217a220fc22712b2269420f872514192d0e5ab815708462fb220fc22712b21bdc0a886332c7e1c9438785450a920da44268b4307364f5492f86832a5635541498621083e2ca45f6cae714de2d5c5c78aaf060a18bcb234b4392b2089c2f4c7250e3d089e5a185e9044e269489e817c968734b42f4c22712b217a49908d7d18d6269449e969d0a5247a4408861f087210dc3a68b430736033ca6d837b03be2d4418e8147055634125a1c9590bd24c844d281e3019e30244c2422792b217a40a882271afa2fb45c88d15227a57145c08b7517262d0c5ab4d158bd235f44ac822717da34b2124c0330c6208a431090e30875089e4ac89a5044e213444a82490736386c6e995511a2a52f41bd913d0339374e5ba8895238234b4a88854b13ae3dec2688d318f024092696cb75170215845b34d158c6e1bdc2cb86b92a564622124c5e918d6536c8898959044e225442693211afa2694b5293870e4209248e086871a2a0dec8b94d15ad4a527444a90ef2c5654442a584c110720f3c96a92a0844f25642f48b91044e0e6c5c98b290d2e0df4914815116ae2abc3159420844f089c1bd89590e421a1c2f48cdb98d6536c18d4227972625644d285e917224c840a88bbb1afa2b4c8898d15073618dc6358d2d24be1c6c1258687044e4d5c66d8be0844f18dc91484a3264235f463588110cc6458420e85fd044e4e0a696c4a31776054437b87190d8a489c3108cdb8a5a09e466d4d15981258ac9ab8be10a5a09e45c98cdba59a218487f8b29106a2b9a604c63705ee0a0466d82b692b3272c49989a50bd2256468a8c091a5934563958a0c994f329c8bb4d0b8d2e4e549664c9d85165a2a4acc9590bd2263a5a1c697093e327259fc44b25812c0659f832d16022c1259fcb3f0ac62d0a580c5631601311617b958e97cf1aa43538be6981305f4385874c98071a1c9a74bbb97262d3e1b78b288bd354642f48932969734c46858e1102ee374a552c37b0612089418e45e98bd2269459a8b4b154a272a5a5d2290a12142cb4e91e90c262d2c36786d32a492d2e8f484390c2e5a7437c93ad1cd203b416c80ce966b1ca49304aa5a61205940a885e92452142c284852d0972144c4838b9316522e3493c8bbb0d362abc69391ea95071a3c3418d148c0730248708c448bd326942f489330a161be4b4e91e92452185c68292e903be4d3c36786d32d1d17a64e585090a1626942f4872900d6498430185fb150648bc6268d19069e565a541cb75172a26462b68b668c0718cc39486648bd3180c2f48a47154a2cd43d4899115052cd655285e9148e180c4d2819d0972144c59a86df0bf646b259ac4b90a2614b4425922902ca0544284850b0cd64e6436b885906062cd4974890d1776444c0f2837d169e388259ad6e3245e25dcb4c8b4a954b2a942f4c9330bd22cd470c9226966b212c91481650c0612340a8852d0972147c289956917262e3490c8aaf16522eecb8045e98c0617a44994991a07a25322f4c9a5109612340b2911318b248a428485e90a3e55a41cf81e513221b4c33596e317c24ba24c8c4a3091a18dc284850b132217ec9484603934a1b743678b351806180c8764a8393ae2a0c72350ed8f5206727aed22312991ea689e894c8c07269436e86cf166a300c523819d10962164914816302be05940a8852d0972147c2898309064246b410b8cd500e21efc63191611eba09e43019699247e349c3d44f5d97262d5c00e8a6e98071424285919d06f6565c0b281611bfe25fc82a91130112494405f894c97a718dc14282b8976f2f4c4a64b4b873e349c39f4b35926618dc367850b226614244d286f902ca48a4251884b10b20c2462c91130bd2147cab48667073e43b4acb8ca927052a961bd895982ca24ca0cac1951eba42b2425c46727c62b4a3d4c7a91096300a3d4cb4b154a299459a895904f602843d4484b976e2a5c4258aca976f09fc8f58c450d361f3c5db92d914e1300e6018ad0969f43fc1a28b4e988f40446238f3ea47f48fc6054b4f967e4e3c5a753af9b0e078a186c28f061a08529d6d5970946345437c934f03c1269698089a527571b7436f952f275219aa68ac69115a657d24d2d3a9260226940e781d5029654bca8c8bd31a0a4eaa56fd3b90c6a2b7a682d2e122665702664c9d7210d2696a9789a4950734540508a8296cb036c6644205840a11ea4d2d1ef275201b407593212a322f4c4d28bcf129926969d491ef01d64c845e98b650cd6179c8b089a496cb4ea48f780eb26422f4ca8c806d00fe052c8998b650d9e1ca49d6894d266e570456984a30a46216425c8d0506f658ecb274d058a261f7c68253ada26657045e99519275747a44a653a58c26198a425c69b1095300eb808c02a743186c23b539986364e4e34386e2a71f15b459c538382c6057c61a84b91af5424e7e18f3302fe38fa762d0791f3e3b148498cc920cd4dfe9e78668a6f7349c84e5377a66e0b8a72cd1c121d239627d5cfab03763dca7bbc4cb09923dda7afd0a91f5a071c7af44f597ca36a478144f189ea13c45bd4da580860ee46d25373807200dc6e8502f8d225c6c18f4f8ba4fe3e2c8b94d2ba6e634ac81753739a5640d22f9c5f50be602229b1c20b2ddd0d5e9a083570522042c01a535fa4221964a8951038b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30be83b8ec321223e745b2906489b313647874c0b9d9611842328ec689eb16047fa41359b5213d409a8ece980b30146ed81791dd930160c581771c0530066008dcb02f23b8a600c18b02ee37e25facdb91ce2062c74c4881a276190c4408fd119c211625f6c03900763c325b5cb6b1ee52fa635e921497cf033c1498470979f2c8c5b682a115c12eee69082b6975f36fc5d78ea08bdb17b48fb4bb19bd2062c7b74b0f961e420c1299068961f095c13090488a0f2c3c80545058a0e14140444ac39586482a451d0051f8605dc79945ed8bda228a5d7c18b1ced2c4e8d38b12975b2eb477d813b20152eb609f81371e712eae87d8f70952f2a5c427cc81109d2ea667c8ef896d73b640c58dec961b0b1c7544a979e6e2c3454b4af38bb22bca5a1cc9f21252c4644a83ed081a45048b381ed83da3692587cf3903163912586c18b1c852c1620293d094d340043498a689603160c2c0900895ff51a48a088ae882313948fd84e708224d7200fd0072012383c88c801e95eb312c969945095e70a143208e190c412b3e8238eb0959b05fc79d4acb897a113425f4a97a0561c2c8044a8ba5da3032543caf50a9e2bfa540c06d185d29fe0bf8f5694b33c9c89f49a5950202845d6499982fe3f524c8c72523b126363948ca48e0b4584382497b872a0a2c0b295f092d31c94979495f8a9a2b924acd6cd0dee10cc3108287050607fc86e8c1486ef0e648c3868706ed24ce1b7871723724b32299c53f0a662e22486c63118b50e361c68ae4916713242688f9490c70134029847a909714fc2998c00906b4614331480b9c763cbc7fd47bb82fa0d3c79847a58b1e1924638474580660fba382d1c707e51aa63158a668cdf4b6c96692c314fd18360b28863175117be13e8fbb0f4a463c87f88b28a33108c306836b0cde146211fc6b50bde08fc2e3467ba69e19e634284be848309042f791f68ceb4884372438984fa0e247dd45ff828a4d3a28cc6790cea19ec2ff85188cfb1a6c305c36f0a82329a25dc151015a044c0f3449fa5422caa1e5d0a109963e4a057c9cb00af015c05785e9015e015c392863324be4bcc3878369044e2ca43928b8123b235545a1434785ee43bcab4910d2275089e3929260815f2e4c02b86a90d0e02bc1b48bbb073249c452340af96ea089c354868500ae1acc5c88697068e24f41e580af10c2463c434860b127a0e645738b81171e127c9348a6f0c5a12ec5579199232e0544acf8b568977163c8de827b0c9223ecab58c710b9a2e349098b568797015c1a3893d1a590d1e02b86a90d662e4434b86850c16089c1a386ed15ce2ca45c08b8f16ea02bc18295ca815f1c0c29689d7097602ba1a3c0570d521acc5c886970d0a0d1c420852d0e06218487f868522be054421986830dee2ca45738837106a2abc13c92f32582574a1a3c0570d521acc5c8860b0d2e1bb45948b8f16ea2d9c33e8ae72452163c323839b060a2d5c1a390d5171a21a41e595bd05ee29ba354c057230e1aa402b8ca30d2e1c84a1c837d16522e049338aae8d53015c3058227127a50e465187210d52128cb4e81db18ba5b42354c6970cfb2ca45c78b67155e48a42c7917716ad182e5c980570d72461c02b951917221a5c5dd87050e8a015ca8c8b910d722eec382872106fa50e44308b2921fe463c35481570a7219f430547458e021c0c86a88070c5a14e454347058d724e1c1be86972d9a128c362911723d2489c18181510a5a1c0c43090ff068a2ca2354cac70e2e2c12301c3870c0519ce34386e480af272c5ca80570f760594b4e899116e918260b293b1179d181e85584cb1f2d015e594860700ae2692303c05717220cb457345ff8de618222e0c49f2d29015e02b86330e52471449944c78c6a202ca8843d3a37a4a9a02bcb2900ae25a46058be9044e26345888b91070625ec26383d3180a45f443990df2cea2a2c140890d2d3a212c5f044c796220c1460586a9159e2eec96f405780ae2e521e9c7bf2bce090c52c43cb8c8e18c44348867237a131c1e985cd0466484cb28866705ca0f2c5b543478d2e201c2e784c710cd015e1a38be700ae0df41b785c117220cb434b8b01161e48a43229265144d17065f3837d06de1d14339869b2a92593443087050b82257c9b689d68b830dbc1be8be70ce65524b2688610e0a1504296922926ae25621a3c05706fa0dbc11390310b822e441968697160248a4513862b21aa496443086070c9643fc1a38c5f15f11706818837d0bfd015e818836f0b82486402b8b910d7e1cac34b8b011aee35d4aa684a32375015e90c85c100ae0dbc3a2869b1332257c62c936d06f6152c4eb9098933340c41b787450ce6552454b8c5900f617c4289936d06f64434874909b20b2404c84a89990b6e1c145878d7310c12a5e34d8b8c8b8340c402b836f044e165c90c8a9717221cac34b8b011aee4274aa684a306f60c0c87793db0b821a5254bd0310bff0dbc3df85e70d6a08cc373833115ce0c142ff8d1e94b3128c52c9257097d296680983e5083d1d168da8ae680af0dbc818874517220cb454b80571ada18ac3128a61144e43946dd474586de1d145798a97159a46d4322869b2ce62b2c62c8a5895e70dbc02b92df0c5618941828af326da2c323a2c7bf263e01ec557805725be18943a24a87950e2ec48728bf4934b3c5c5c84959975e) (ReplayFast.packedGroup 6 0x50cc18c4205842e06ae00d85950b2e273c4e989cd09d6274200dc01b040a01b48f781aa816b0db42e9401b840a13a4029804f003602d2102c1ab040a022c10d81ab0c1e2d0210dc08b0356183c36c89210cd106ae0d5821b287906ae233859b0b2e4f14139808b0dbe053436e801b0d06145c07a81ab1886165c68e889088cf221c02183b928d2006c3938467138e22362ab89ca910f221c6564297852e0a6c60f48878436022c34888238dbe0c6a3b0c137026231a2371c0430772165402594591119086e03086e30116086c3b087270a021c2c20c801b0d06185c347869108ce27b4afa850b2452208c24a886302d20224115837a90471a4434786832bea204451f806d15a51b8e34188870dc6173400d86910b2a166c3b096af139a176441189d28ec3221c48e421b910e1a443b0821a8fe704dc3f9421b8c1e086c333492b81f204a23f9c13d18e9086e045841d0db224ac04586830a16086c3f9492b8116221c36c892a8fe7010c6748d9b18ca30f41ff843f0fe524ae00d86c10d061a3c3488d39191a3b246a648878b2e1664045850123821b7c36e83170036010c1dc859519da347467f8a048a2f022c36f86dd0a2d1ea6663970f2e2e29c2363c0430b2a30a467a8a531ac51a9e00c8ccb01c23072301c0430772183c2cd826f2a7d02d658d88868037022c00d952f016a006c04586910b2a166c72886dd27520c648078d30816b180c05a80608c07006c102d52f011502d600d808b00860ee430b860f08b239448f7870b03fa01b4541854a80bf183c334401b959201842cb8599011614048e083690c2e1f2c0a8801b0e164414233805f00ae0dd42ab8551016a253459e8bdd1b3a1a9c3018ac4816b183c8e2405f8c1e4714527401b8f96165c2cc808b0a024704341869100361b7436c80b50a9610f4102831d17461ea4390839b03b24c7c892805f192230c45814205a4fa20b452740b58116140405a86170d8e2a0c026806d040a150c40846c78116006c36e87cb016a1a4418e95190b2e166404585012382185c2338a3f08f601340778169011610641bd822b1481006e3e585970b32022c28091c1016a185c882846700362534527847b1b3a01340ed8c530d8e31ea00dd10508ce022c28086170036015c54185570ab60134102892a8037441423385970b32022c28091c108321a0c30b8691147e11ec0268f0501de05a491086e3063a197c00d40b5811614047278c930116010c1dc86170c1e165c2cc91c100ae2b249f884591cc61b74385854b1506013c0288b030b0a02d2731c08b1e9e393c02b9105206d394664985169c9f022c280808b1e9e393c51f872708cd393e04591051c9e119a649c08b0db21b7c348860f1925393e7a78a3e99270c745d18668989f313c3904b1f8aae156c49541698c2e166c2cc8169163d31ce02480471925308e639818b184517be1b585ee9c8f18cc9be4db39cda065c6d94d31a7b208c264ac07300e25592648cc95199a04cc6484c95826204f464a49999cce26647ad45879cea393c2c38d309c8b4c7c8b682449c87128c9398db4802300441784e3d86f62614183880d237d38ee0aa8153164d38d671a8a3882f33f3c80f81791cad38d651984f3145d386e9698c4a9c33012c0238fa1228e16247d14dcf9eaa0c946e74e138c6a4934310446b8c6218d423593f90cd52af655e90349a8718546a14b4d92fe12f253fce6314fe3f4a299c5331699383e0a6900299a31a34083965e98f31b0c77c4ac998f23074668819718d9114e229844b19c1064e75181931591380e7fe83271fcd37f6015802300520a1c6124dfb82ae28c2514c157145137e68338f8f1f3d372e33593270cd1350e10785ea9a633f2c728817f1e8934a621992ec9a1b37f46e881871dcd1e0669887811dfe06647094a5194a228a223ad4fb085243a423a4c479b96311a64cc16f141929460ab8a5098ab34a462a8d431a1a2d9464c4b0d86c6058401a4acf961a2b3a6f4c4a12906310c27345e3a8d2178c4574c8199023fd26e9c039007a3d326e7c32920ad372e6e595811f69372e0bd81911c0d36fe7998fc3030642626ddc2e5193d36e679b8e430316402244bc8971b5f3f5c70e81971e1136a685e85812171365e0c58f5a998b0f3425f4c058ab615445e44bff97fe420243fcc0510fd215e42b8cca831f3cb47fc818f210d323e6478cc502ee33aa6bbcf9b1d82423c8318b6520e935d67579079209e0b2475b438986d60e226b6d223245247c2387c6330e1d2ffe83e8eb720f636847df45eb8bd609125eac6150cd12b46a9d8668958f2ffc2a78bd4957f3b6c0bb8f648bd717ac1264abd9faa05e47334323a0a60c8c7c64567957e2af4563856715a1064e0c9818f1b5d34b692987de98bb31747e04ba9887e22b2405c80b2b3a2ea2690ced91e2a39cc5b28f2497532ea47fd4d1f8c6a199a586c2c11619345682c906f05863ae2682c25904be094c81d4b019602429267cce271e2a062c7f2400dac020032670c6fb2c3100367f28fdd001a383a618c043043224a40c58c3097cb18d4ae08458826b2f9409a4ca79b2e285a652cfd91fc209447ed4c819e52062c71a4c0198023ea2187c4ad061e042a638c0351402506a566ce47159a3f1262fcc9f1ce931767b38e931f7a2d947dc4c5b9c7a316c0c381831b9d316e6fd81991dc9)) (q (ReplayFast.packedGroup 6 0x30ee5ea82e098630dcc93f4be197c23baa614d2b11b952dc691b8e8283db407c0d78f9e838307040f644eb89d62dc2612c6370d11086e79396ef0435308e4d194450069307e3268018983b19cc18d4c1b95ca2ab447d8b8494f718b43158a7a982f1adc50087f29453025c310415582aa28a2601c0932a592afe501898092b7147c8b5895a91672afc43f43cb91660f2a5f3c4a12c052afe26584c9157e3dda5f0d24714052f76ae385d2976b32743aa456d938a15b44e344eb8ae213aa5d9c6b70dca0c444a04b7196fe15bc5b845ab8b561cfa229c0ef2461001e00384529747001c6fe4b9d800e33425cbc0071c2511d600384749683001c6014b3f800e2cfa59ec00719c1136600384d89637001c5f345ff800e17fa33dc0070cf5256600389588493001c1244347800e0d1a58bc00726752c36003935e9607001cb344a7d800e29f2578c00726492b4e00392c09593001c5f04ac5800e559a560c00722cd2a0e00393bc94e3001c9624a53800e5972520c0071fdd0abe00382ae947f001c9a74a1f800e4622502c007218d27fe003914c93f7001cae649f7800e2eca4f8c0072c7527be0038e9e92e7001c68942d7800e0b5a4abc0071a89252e003965e9293001c6a44865800e2192437c00710dd0ac600382b09153001c45448b9800e22e24a3c00727ad0ab600382ac91ab001c46a4943800e255a4a0c0072ba118fe003863e9253001c612491d800e466a488c00713dd242e003952a9133001c8904893800e588a448c007233d221e003911e90b3001cab44857800e558a422c007243d201600395208fe7001c93747cb800e52023d4c00728ed16b600385ac88e3001c2384761800e539a3abc00729551d5600393b289bf001c26f4751800e4e6a3a1c00726991b8e003912a8d8f001c9a846b1800e4cb2353c00712e51a5600389fe8d23001c5cb468f800e2162344c007224d188600386208d07001c34a461986de2cba30bc38b15e1183e30a86628c0704b4095802900fa03322f5c0070dee1c6469a451982ae14621c6c38d155917661e382308ba700b4019843703fd174631883ce8b57071c5b542b5856a1cfa2d0c5ab0639166e71d85999bf628822cbc9d1136e0a844d341a38812068a2cad3c3161913f631b917089d715cc5b144e994260dc451d44cd94d60dc45be44679b5655ba1dec00701da486a1a8c0cd0ff10bfeadb81b3035e3a1a177cfab035206bc7b041ed83da3d7c0d78f62859f09ac69742b5836a07246d98e9a838306d47af41bf837e07040da81c91d1906fe15a81bf1f590ad60d481b31d210a964c0838f134d0a766c485ea852f3624696425da446409a111c6bb1e69087e0368f2080bf01c402f40438262010a10cd6812b0d08161678d4283db06a485441ad854a4d8a0d5c0450ea105a63588cde81730d541a840abad8e287a053c3071891022e1198cdc80c348340f1405f8446456a028c6931e81010e0d6894a80370fec26640198c5a2112004c9f10e6d001e03080091502001a004c007003632540298051009e1a0c34785950b2e5b1c6be8b1b129225044a189470b9e516c27e4007800e00249d4808a8013010c00480190d22176402f40098086186430782b900121a4402fc467063d00262e980090cb63694003854b01162a0cb0440098c1e006c00380090cd1010e003801b0d0600646569471189e07f200cc4eb000d00269ec96e4800f001c00480190bb240ba00cc009159214b43488205063d002600396f10d220c7400380190012183c02f870b0086198a02fc00900361a0c34784e906f646740b48dff0e421cacb6c89868033001cb788691063a001c00496f10032010e28b808a8033176414a80070036010c01e83b90d06185c34786190b2a183c2cb8b9d1b4a198c2a582f705fe2ed43958a830a56022c05c9535285e1c8442d8ac11b7a103c3ab87610e861e5400c83bd1126262c0d98c408033010cb7685d10b42087a004c01b2e3e022a003c043007a18642ca860f0c06006415c8ac90d4e119c15a829d0d8e0a5c5388009080609742d08c1f18de0bd409b87b3000e5032004c29719fa322c61d8259001204dc3aa8d4a8033006410b805f0e1614b400d86830e561c84053919d03d9029e00d868300be1c2c39587210c06006418b860f0cce1a9c2968043007a1a3c2cb859b0b320a541b9822b0d12022c20c81ab150650e40ec81db28f6152c89e91251dae029c6b68c73087a2c0c6c68741125230c405582188357085c0d586a70c1e199c021803d0b2a165c3d48ccb1fda31b46738ccd0dc604e420191e505de24442e7890a8f53010c01e87f318465bb420187a904ba47223d4c90503d62262371c597057e577478288568d13017c3858019042e14b40f6c7cb0355006602f870b0c1e180c30c82b700860ee42ca8cef00361a0c34786910b2e1cac1bd8721230e4ad41a780b92bea1f2c2a5843d0dde07b46c686e3003227dc99c898b1915180e00d85950b2e022c20e9565293e09c448e45d380365c0a02fccad00be006cb72869119ad006660e8c1b182e0064402451781ea106458b44e980860ee430c8691130a40742748d9089d7006c27542b58c32183c15a8043077216543d444678d22119a275d44127b25592274c27300361a0c34786910d124bbc97189fa88cf180c18d43bd808636641de8c3a8437) (q (ReplayFast.packedGroup 6 0x75c7df80791ff205dc05640a580f23fe40518eb703ae44b47df40a3814a131479683ab0342028c33f8f888147028c05284c500f23fe40c78f2d075603640d084db097241f483d846907ee232c3c581f0814b028c0d58fbf014a444c7c4475f8dae536a052c0af01463cb41d581a11c72029422f84690aaa156c83e89f524be4582052d4c70eba1da422140a380f23fe4842813f0756160c46187891b5a028c2028730814701e47fc83ab210a04fc2c188c30f1236b43c38bc30f0a35640c7852d01b2068469d8d371c72023405280a31976531c317827b0c9e1fc4200873189ee17ce26280ae875701e468e41f78a3e152a0d5c15100f23fe406c81a11e5a3b340d58767036f1e1c0f841ab9e5a01e47fc813702a23b34a3940ad834207c203ccd011f1200fc0d08079210a052c0568eb7009a03ac5f78c430112420483e841509a241eca5b87ed0ef60eaa056c1ab1f7e01e4842814b1a023e2401f80ad098a134483e8c4301aa02bc2a685550e6206da056c0ad035601e484281a103ee106420a840f17fd07de6808f8903563efc03c9085029600fc0d081f7011254bc06a908108ca12243ae87750757212479641f7835634047c48fbf01fe0684029806d20fa11a41d5877703ee4c3483643ab8ebe531c71c41ab9e5a073475b81ab210211946808f89034204bc07d8e390387531c982875c8357073c83c81cd1d6e01e4842814b1a023e2401f80f30832417c044904f05ca0b2445b40799a023e240d084cb03563efc0e681cf1d6e01e40a48f2d10921ddc3af8e391e5a41e47c4803f0342023406b867103860afc722904e80f306ac03c8fbe835734047c484cb034234047c480ff107e1dcc3b381510e62110c796414189961604412413d8412537203cc1cf20f2073475b8d011f12132c277803f1e5a03ec03c908101e60eac044905f1926413c17282c9117d00fe03f8083040606ac7df813d1ff2063c6898f2d007242140a0803f049e06842c189050be6075c75b80d903ea1e243c585df29de5184202908920f642041d6844f0bea4dba2f9c13d210a3fe42c185f31a260cc48b28ae68be73cb4689813d210a05040d58fbf0342073c0ec81db1ff23e2475b84cb0b0603642f2cd410ee21e147f581f2827b020c03f8203027913562628c94827b3fe426a8f891a263cb409e81a11c723fac0f4903289ab06ac7df803f02024c6221fc585210106ae0d5843d02a2344c0d08e3927b23fe4766813d114e2f0c3c39032835700fc689807f010e068421f8eb727b23fe40d5849b08be38e4a6388c10eb506ae7fc813d02a2093c84084d51ff238e476681aa89ab101c1ff8405211241ec84285e50016135425c924f0a4a332221fc08300fe10fc1018ff8887f00fc65490811a26020c03f8071034216140a89201027a32a471c8f49006e4204a0a81f3111610fc3c487b920f642242f9800a91833cb407e9330866b023c0c389dc807f00fc9ec8ff883ef34047c481330342134408c403f849e344c83e83351f7e38e40fb804b1986037c01b813d23521dac01f8f2c83ef421c71c80df006e0cd49008d13027a41f4025824f034246ac1fe81f6866b41f468983311a5a3e24099833519fe3e240d081cd039e38e475b916508d2134464143359a5a41f471c83351ff22304661c3fb07ee421425c907a866b38e47c481a109a20cd40ed8eb708d2531c3ae87751a823cb219acd131f1204cc198824f20f2459466187790f8e0cd2696d07d1a26068468081d71ff23adc09e84691c7202347f587fe9183344c6808f8902660cc412781a1039a073c75b916501ae2304234950a9a274f646898d1d9fd63fe2689d06d27b23fe471c80df04de40fc01d807f010e020c4bb904f009209dc844824f0342344c8428d1d080641ec9ec8ff90972063a68ec1a1049e41b403f8087010625dc827804904de40fc01d93d91ff238e406f91ab1ff204dc7964d13827e10242c194e887573cb41fa841908261034842907b20fa04ec1d5846909920f54087c7e50ece043a680c0c31d6e050c0fe82031e5a072c7df81a101aa03cc71c873121021194b6094c90912421c83d875d09721da4842813b261d030e0a180c299ff063c7fc4cfd81b23594461496592ca02ca67ac41b1a0133be66e81f28b47098c2d14ced826e05dc8a24ce981fa478a673c101039649da670c199262653e20fbc1f72111337e2888187011e5afa0f4c7870ece110a0c7c18f240e421a0c7c1e9031d337666e81af1f1133760d081b3035206d475b8fbf20f20404920809302d60d3c93f48478c6e2e8a0fbc27504ee41b409e81e90a5a063c796955d0ece1e1c71c80df0afe07da11bc237108d2a2670e85831ccd0e1e1c38a88888314048a141ab811a011406f8037035653a20e1c1c306521104a4a4cd1883a022413b9446999b429c2c29010999704946f4498b931617da663c697016932b63a19138992b386c4244c93809e480a648d2412bc93236250894292831adc4a04c8b8de6453a63dc1cf2b5528a69358a2901a531d6aa48d731c4131ce35b875098df1a4c18d4c6d835a4cda634c859073d3196316870081730a3c05c823121ed314e9c3927b07dd313e143902888a31144224862088c7037423188ca9893077c0f0839b019d310634b9396987b0e845ee921d05be353c01a893b0d7a16b2354c62d0d51) (ReplayFast.packedGroup 6 0x1aa410884332d3a489c0a889cb0a5a2e449528b28857b055c266829f14ee2d7c1f2837b13a62e8405082351cbe389a108c13302ae546414f82110e2e1f4c43682bd14ce4a4c53a42bd853e1c5c3e9886d0f9e46f4182843307360df4a8c83e52d3a489c0ed852d2da202d416283d10cda340a108c6a90266055c2668a6305da09ec1758211083e2c92108c4cd16425464597929310ce1f8443487ad10c21a5c14f86a511c22374376839b06fa068422f84f322961b24199821107ca2cb2108c58f0c9208d42ea883b059a177c21282bc8267055c2669519053e04cc108852f0b6e19bc43090ff111508462f9813382ae133414f81331726328c108886121fe1c5c59442118d5251e2099c39b06fa055c2669519053e14bc09986b9042219bc53b8b31174a2df413d84a10d4a45ec1f484ed0466044c3a342118d720e6c266829f0dee218487f8717164a063eb1b917b04221d42099c52f168e06840c7813316622c845978b2d14c62c9c35484232526163c324827b22e904ce174845f060a1c5c13f87cf0f9a1f443e987ad237a1ef439d886d058a1abc32488fb046a22ec19785cd04c616f4166813307a20ff406d800524ba441c3e2847d0ffe0cdc361858a858b2e849668b9e831f14bc2a5837b1cbe416c11a82c5165a29cc5c2818f16b5055e174829f0e4a391c319883d24be1c7c8b792f30cd20da42e68399015e1ac43a287f115562de45b98b2502ae34223f8c7f1114e20a42a68c1a914f437c445c71726211d164d089cf132e26dc4e489c30b1e1924317842319151ac638f839908364bcc8b7925f0dee10ccad181630d624f743a2829290fb1ae48e84837a7b24eba27ac58509e9209e549854d152918068b784c6853f0a7c35d86012cae02bc4af8ae2853f0a7c9ea8aee887f10fc93a460195de0a7e37e8601151e54645768827015e1bf41cd92f328721ae434e8687232e209c26686f715c603248e68ad5053e0db452d429f89e61a5c06491cd0dfa20dc43387e122961b24198887d0a9a17348e6883710d21e9c52f8b0914f609f42e78b0729fa0a7c886866105c921f606491cd0866574cb4e866115a60dec6a790c5063120de34b8c6521aa2972413c6fd0c02581c5474601899a209c3008ae5083f1bdc35d875106121284b63927b26ae301c20f84b90955180656a927b06fa546413f8aed0d2e1802413cae7104e15345714827aa322b9c26686f7104e2b9421993572d3a14b40b1887d15da336441b85cd1a1613cc571487d95aa0dbc4d348378d2e0afc96688670fc22bac571914b0b9e2ba4a7e8631254259e43104827857e2b941f2d38724be1ae437b84332d3a076c0af84772da2196c32a8ad307ca171c10789f68e07209c381482f86da06aa380c4290e011ee65a886828e17190c14186208e03190c31046019942269a2f2c4cd166214b429f853126ae26f22b4c4cd166112ee182837f04fe20a441790df0e7a1f0441b82cd09760cba266c399105a4e1cb0a893d24d2179438080af0a96275c30085690e161ee441284cd10fa222c2a68b549117028473c487d9ca638dc1608e2a899b13345a9866f0c5621a476e8b7904f61e945b9482595561fc62a68aac8e1718041cc92691e4e44fc38546018e02455c06486008f7324f4b0a899d015d1c2e49e870107321c7c2a59615015e49a441686610c022ccc05f8c6b06011c061cc93872c2a131a300c3990e3e4e1cb0a893d0cc202bc2a591091a4a510459945e5ac2a24f40578b7d0b6f15345c44569a63e0934125938900664f6463594fd09864fe45994537a1d2113c915443188620f8c78296d084770ff42db823b07b114662178029189e188224ec081010a021c665443f878e313a1dec50117650eae59e8a52848f1bd4319892883d304c40fe96a702de07a41bc874c83d35a9c098816f03d226445198b8114de05640b78b57014214dc2b28b7522de1c2c70241e983fa1d320dbccad09ba4a32098c9cb146612740fe8545244e10cc30f8613245252d437a81b706ea04c461b802502023da452a9237077a4ba461e95c0836f28cc24e837503fa15149138433296a04c4aea9487264248247b441ab8c021c020c7c5370a3104c62a28db4815b14740b640a590b20e72051cd8f021901e643e948513f215a44f5403f80f23fe401f81fc80f33fac66e803f1301010e9a58488807f068403c8ff901463adc0528f89007e421471c80df015a42040c78583099604c4654844f20f610040214131807e42140528f89099601e47fc85831c72037c0d0907d09ca0fec02b8bda815b00fc842840500f23fe42c48e3901be02947c481a10996010e68e8bda807f01e47fc8043087e01e47fc80a51f12028c75b803f03422fbc0a68f2d20da02b483c80210ee21e14b708e38815b3cb40518eb700f23fe40d081db1f7e3b340568ca9087a38e406f88a7178606da056c0a51f12068483e84d10cfd010e0528f8901463adc01f81a11a7a04c48408bef029a3cb483680430042514483c8327209e0b74056884909a241f2056c0ef195211bc31a824680873cb483680791ff21dc43c280ad014a3e2407d80a31d6e01e47fc804327a641e40ed8fbe826301e47fc80a51f1204c40d080e71e5a17940528f891e5a01e47fc80e70262131402b81e919dd029679680791ff20294056c0df1c71029605280a31d6e)))) (q (q (ReplayFast.packedGroup 6 0x13c1b9871f072e3c9ca8c850c80a734ac31a86690cc609d402783730e3e0e64519916f072e0d3c9718f2702561fe2027c04f22de18d43328669083654641838053222e336c93f8cc5293d014e342871a809f54640118307247218d402793412b560d9414e8f270436187ca198133063209b418092f1277e537c331404f80461c7c31a86f712162efc02786b9143d013e01186f70c6a0d6c310842b12160c1c91c8e5f009e55bc17e89e322e6536c565404f9e4e50cc18d404d8d1e152a012c4f51fe5008e54080250046241c2a8890080470134027852d244e220c011804d009e150429f842d12490136029804d2da1013e038802500da01cc476804f0ab6227449b88cd02ca239a027c053009e139451987b111ae059419688ee80e7220c58f805480e30094036804d009e0e1428f88630abe15cc4984025804a248a037c1af1d3901b6026804f066e01c2012c06f00da080c012889b1106008cb678c93004a015429f9519009a013c8228f07122e238c46489331179015602b8a32804b0134a8c96cf1926013c17f8917120e13cc47e402392360094199802300aa05ac036806f03f2013402780718ff2226a02ac0710a8a01c40368053009a01cc02a954721d6126c48382eb181623e2175c8830a7a23d202ac88315020154038806f00e6143402b8b3305d6433219bc04f009a077a038c04d00da01bc038833300e634640278a8103bd0cce037807106ea01ac176c33d24fd0bae0368073086610b424d42d18772111491242cb8dee1c9447442bd8d5e340a109c107202e05aa108d2bf083a45ec13586bd2bc212841a581470112084423c9589018224b2108c4a10696051c95f86bd2bc210748bd826b092a02220b4d2f304261334a8c8027053e08440b48b2f156a2e7c165871705d21f3c1e9967e84230a7ca8c8213099a4bcc38f837d0e361a14343916f0356009c37b8211015e0af47a8829505a2563448d8b7d156e192411a85b709e610cc295815f159216ec21f8b9a85a34b3443090ff05a22a7c41292b7251d0b469668869237a1a5c3818b2d11f655ac2e6849e857b0da4168831a84230a7ca8c8213099a4bcc38f837d0e361a1c013916f03561bdc4d082110662270c4e989b70c561a5c182827f1af24d841b4831a842326841be821113420da415e830505a248d44e6892f139d0b4631b93f725ce0c7c94194db045e527c0578665150a0ab4219854a857b0da44dc8b2d063e085c11785a51399084e6aa8026842326dc45d89ce835754448d792230dee10a4013870b0e0218dc5d194fb08160eb46278c5316a207740ed897f021505a64e88619174904ce2f095c8804f04cc3928026826704cc92f8600804f04cc91180c52a221bdc4028635232e546424884cd163600cc10981692b764b9c377903d18a6009c1684169acf20dec18c413382d206ac2b481ab026608442f48b20842325a4b2b829f0bd2298c5938a9f0e4a18bc378842304f6497c38f8b2d06fa1eaa0d5c16902660a7c0d58433042250e4342852b02a2595c5af8a770712274a108c1ab02d204ccb2b8b5f053e29dc55b85b313a506ae0d593a7035625a40d58133053e0af41088a6d155a16cc4e442bd954e1c94723925f06d20b2c5ad4211853e1c94723925f0e3e0da41be82110fa2203c15e85c1058b15344e542bd96f20b2c5554211860a1c5cb028342835705a40998a7716be2e242f789d2831f31ac990830082d30a7c37e86a902d20c140c782bd0d2e0a6c175872106fa06ac20f89d7016a084452b41ab8dfa05a414f8305031e0af434b82eb0e420df414d86a9099a0bb425181ab05890bb6175872106fa0a6c14f8169057a1a5c0c783050dfa1aa44eb8825016a084613f821114cd0bae14d829f02d20af434b818f060a1bf435484cd0d0a1aec162837f035747740d54211842229b214dd4392c0e0e6c97980c905361ae43309109010a51049d742bd826605a437e951916ba29d497e836d04fa19bc43487a71f7627420c7d519172205a43548697031e581c057418f853e0c145578a6f06fe20ba0b4c6fd099a298ca8c8b2f164204cc14f86f716524a4c43487ad02d22c9493d960706fa2a7c13d818f165a192494f418f8d76581c37b818e82d32c8494988690f4e1bf42a68b270866298c590837b23ba26dc8618e4b1f7638b413c81578cae1882099c6f705d254640ab84cd026649ec39093870d0a1a740b486a9057a2cbc5948b250bca2cb42798c410b9a173c2a68b2b164e0a6c31885b1086614ac31081632cf10af60b481330e421a1493d81572a320a7c15e8a7516f64bf45c8836d04fa15343378b8710c210cc29590ff18cd0af614f830502d21aa409982e90d2e0a6c15e82ed05d62aba176c29f060a05a435481330e421a1493d8157099a0b1415e82eb86fe06aa162c6a923ce295c412827d08660d24295429ba4f60b120b4c1330e421a749c3927b02ae1334a8c82e9053e2cc45c98ba516fa2e842798169058a2ada0b4ca7704fa0afc1bf8649046a16ec25d8b9b11f618c42e685b1263e38a414d8168858b03248808083106d04ce0ab84cd23ba04ca15ec157099a4772108c6f7252621a42a687a514d629cc35d818e82670e6c1be8157099a546414f8133156e2ad454f8aa714ae1aa434b830504fa4d8429693570a6904ce1cd837d02ae1334a8c8133057a) (ReplayFast.packedGroup 6 0xa04b2747338e66512240dc2112715203e1ba85b88e774ee4101472383ce078407580ce8dd715344e345b9a5361bac0358389060e18e411685b9140e0c6a375d341060e56ac31c82310ba309bc18d45b9860e0d941488389078e17bc97783568b17009c4ea4429885224722b0c5510ad628ca063c561018e2cc22b0c7250ac1127639181e91395031e59486f7087a203cb0386bb10522c9c2548705018e13bc3758aa30f1e16e48fc890b093a1742063c80f2c0e26dc7248829164e1c14254881b252621ac39d88250d7614ec37b855d0b162c8c23e93cb018e1e3a414c5531049203e4078b24904b203c59296071441206e2b08727165d203e594855516460a6c40d47f1892a18ba060c5b3092a03044799135187519d633a80850c91158640785610fe21314979882516722b6451995a3022a462c4df81fd1c923df2412d2f30fe2206e2ac8a20901f1fc42b792f3144115863f88561101e2cdc979856f144915863f8880f25e615842b28a22901f2c9c14d87f10aca28823ffc54d14651fc68b78b248fab026429440238a8a008a0c9c1c903251f467d681811df91f3e14195b886cf4f043a383668a0b2ca45ca8ae729fe2aba1a5c50506951f360778a408f8b2f5436296e287d30dc4632421f89ca5ac409081230e8a087c249805284230fa410847bd8c2a03bc34840238df255d4a5a922709461a0c04d802286870c141a147b9a4d256ac37b8637121613f450f47b181121b8a3d5c58d0c4a206a109c3790571008e0118212887f008c21f478f80461ee228cc0230a311e060118cd0848f008c12347478046313a3a2c02318451c2e0118c168e0b008c5ee44fd804613f22e9c0230ba5165601185948e03008c5f546f180464a0228bc0230a2d19d601186748d8b008c46746b180462d322f6c0230bd91abe0118ca68a0b008c28246a9804631c234ac02311011836011860c86af008c1ab467780463e2a337c02325f119b601190f08c93008c97a462f8046488215dc0230575186601192f08c03008c93c45f780463fc22f9c0231cb917be01191728bd3008c8ca436380460d8a2f2c02318c517560118d8280a3008c02845cb804635ea2e2c0230ced170601188ea8b7b008c45845bb804625aa2dbc023124116ce0118c4c814f008c053456980461b1229ec023187d14d60118c348a5f008c61544f5804624a225dc0231831127e0118c1488f3008c60944458046303a212c0231795108e0118b60883b008c5ac43f380462d421f2c02316290f4e0118aba8727008c550438980462a6a1b3c02315310d2e0118a488693008c50b433780462802199c0230d290bfe01189fc85d7008c4f14249804622aa10dc0230f1d07fe01189a28113008c4cd4073804625fa036c02303fd00d6011803480a7008c044404f860e1bdc029875100a61c8412491870c6a4ad437b804f0e4e01cc8c986912446443c973806d0fe61c941838e0f043655c41f585cb0b8a4c7c2e6865b0cba445418f834f0ff228cc2fb829d90fe16046ec4249804630cc443421b8c6a1fcc9458023060e128c55084a70c42266c10a83172ad905ae2c2907e80e701b402992b5230e013c39287270dee01cc0b580230fe60c1c31a84a31542129425388050c42266c0fe8a2907e610bc12495610ff256ac4c5831d221a086c259817c843718d44028a290ff228cc4598c011432287411a8a4a82d701cc02992b50e420c1c31a86f702d6201431083b1263e0c720b5c307069a0c6a039c053060e1bdc3a8406d80a6461c18386f70ea22c0a029c04f0e4a1c9c18386f70d0a1aec38c86b924d2014c263806d00e649fc18e816b264247bc0db9113028e38f49d7416b8c6a12fc5658cc529be31b43104073a4d2464c9c881451c1a4c349d78e3d253501b6029804f0e3249a435c86bb0d0a1c9c18386350dee01b49738e0f1596331403989470c42527c9e1821b266d01b602786bb0e4e18d4342871924fe01cc99091ef0d720c1c18e910d00da131c914805302d65a4c543416b9f06161408ec11d1fc6380a08ecbab1ee902e62a68a3080e7008c18384bf15960f1459e836680e3160cb4f406d809e1c6491486bb015e56540fe8a3324d21c9452386b9098e1a14393863500da4e4470793c503822b2c4288b3d16e101b6036804f0e3248a435d80af2b2a07f451992690d72131c34e8685060e1bdc0388635159649fc4a3862106aa49ac0df4071815e28cc3938b910e4a291c296863509de31ac25c831d2a7e17346858fb080db013c38c92690d7648a402986850e4e0c1c9818c6b27fe4cbc0369355015e0c74aca823080db013c39386bb0e4a1c6402992690d72131c382930318d64ffc99091ef24521a141838635067e1c4caf893552226501c697831d0cce08c41809595057e0684036807100e615f47c14073936614c44d640718f0239842308bb880db3b5c036832307261f543ba9693135604747bd406da16e161480d4053809e1c6493486b90d761a1439386f7091e125c1f880530046196c1838635089e112c59f83b705220a3c01a92e518d64ffc6c24053892e1aec027865b0e3249a434287270dee484c02984510fe9014e01184bd18d62cec05c404f8c6a1bdc02780530e361c7c1a6862108a2112c3fa4053809e0dcc31a86690cc609d402980f1234a0c02029d16f0c6a198c029841d0cd2)) (q (ReplayFast.packedGroup 6 0x348c074858100ce074c0e88d5118a20b1c2328763197d019e65780671aae00046ad80091aba160401d8ccf00d207746288ced18ed01a61d6840b1ab610140d08d2301d201646a8836303ea1e246d684f7098a495cb2d8c531a4d019e0008d5b001235742c0840500b21644aa184c9279900260338caf001231da033c1a10002356c01d8d230b220404b31911303ae4c646a884c518a2355c16394d1269201d2004c0fd0012333c0bb81a10076348c0008d5b01d216149e44009834200046ad803b1a46164c2c8858f19ce074c0e88caf1aa231441eb82c7008a02446ab8cbf26321d6c07c82530e5d000601d8d2308260004667895319ce093c65780090342074c0e88d5118a20b1c06d809101621d743c8879d043a341c13286c319e50026209928912a500060008d5d001201063cd8caf18ee06a41338980801300240008d5d0afe12e46af400998ee00246ab803b1a4603940008d5d04ce01640d081f30f0e1d9c3c287e3028e16442c793c9265203e4657812903ae1314628846907b900260008d5d028e104c608931909b6010408281030175000601d8d23082606f403482530002019c0a28d3f04be333c072805900ee355c02584c9001101de03b8c51037a333c129800118ee099c37f8093195e06a44c04077837a094c0008ccf18ee099c0d98980801316442c783fb0011019e6678c7704ce014c8e780ef195e01dc628400180023584204803b1a4609840d08069037a333c072841300b207c46ab83ad0b06019c262812100a603bc6138c51090a2004136406780b253b463b8c5104ce0114a744001837a333c01d8d231822019c0008d07041e355c12981f104be096469f8cf3028a31fc4a48a3e84a700e463b41f180960684072805923521e2c63b826703e1083e1d685a9041d0006129800080cf068401d8d23037a333c07280591822019c1fd8d57075a16a42c1820f1a0e09d410e420fa9ba170c107920f0c4108762c9858f058101a601d8d23037a333c07280590b26163c03f8083049e01a40d0821d1ac233d4683858303ea1e143a582c184720b041618d5103ba314210ec24f0b26163420480011a0e09a41328d3f19e617744199111043900060d080e500b2164c2c7800118a207746a88583058208e413ac79f03e9000602485930b1e0b0c11c874b0f3a1cdc3ae8001016101a6127808300fe06f466784130076348c2c98591239e04940958caf005203e408184c518ee09d401c8d3f0b8a25dc6b08d0708120124164806918a2024439641bd882600ec69180590b2616440a1895319ce03cc1278caf037a4b5c93b84c5005203e40818c77007209d469f85c512ee3584683840900920b2462880db01224082164c5930dfe24d46ab42758052163c2c682751ac209c467a8cf31a0e0eec15f82c30196314213ac029098a30442c8858f0812177441887e307b224446ab41bd99ce32bc12781430076348c2c9858f03a607446a88c5101b60b1c0de875d0f3a1f9c11c8d0704d24d0c69f85dd1ac100ee01d86611acd09b602c84f684cf062c613424989ee36b49e3406382ee272a01dcc2718ee018c6678d5b007622c46ae4077834a260201dc063199e01dc69f8d5b00b2164c2c88147082a00ec6b0916918a201146138037011a0924889812901f231dc3a687328493164426284db1aae43649a494d08077051c07380590b2616441318407007633cc1368bf918a2309c0228037266a023439a892b0e5900ee131803b0e6a444c6578c770d864c1c46f40638b1e163413a8d5d082a16dc12482671ac209b46838cf300c64a340e981d11aa2314416483ba80c7163403184830fd509d6078814300ee34fc6ad8059080a105c87c80531a0e093c13a80491ac2177440988c5184d105e2c88417081635846ab85dd10621f8caa140779ab630442c8858f028a09cc45580771d6a10546ab88b3199e339c432833d195e354443783d703a23142459cc77184e35746ad88b18b12062c4e548ab9ab603c40768ccf18a2309c63b808d00b2062c48f48a7882603d403b489d8802226a361c5930b1a08722eec58f0b1a1b0c13184090bb9226e2c8858d0781099e13382488e6b136c6ab804b00b2018c1fe94ea80c716442c784c509b6355c1fe83d880bb051c2c8858d078241ac46383f50806356c6ab8d6101e6136c2d9901480b30164667813718ed016602c8ce7192e04bc63b404388d2010a02cccaf00b231da02dc08f184d01660978c970276357407e805d00b601640318c110b2616442c681b70342074c0e88d5118a2024439787350eb61e540de9495043a0afc683931f19e5222e5198a310a6228ea441ce11035e37ba440cb750ae22e5240ec9cb03fa2d2a3e8d289103a050ca78927682f71f440bd818d1dd1208650689ca871f2e541c78ae6893b11e435d87210942127415f87f307391276557849d08f21aec4e592b51466328c34b882111e221fc29c8b4f259921fe97d8b809043218487f8ae710422ca224ec47922de12745c944799396581c35d86f7155e2b9c9ea961519462e4c594869706de12843a8870306160c2429684790a65218e35b920517c521764858a1e898721742614851a18226da221c199088520f625880348b2b0d842ca40a7a31a029a41dc37522f120de1bc806a906b0f143a3482f821600d2414c48f0c6a20d481e482585ee) (q (ReplayFast.packedGroup 6 0x4ba44698fc680b7005c025c8971395010e06f8e4a802f005c79f904d00b5005e00b804b098a42ac02190a7080a160479f8ce719d23f1a021c9611f8e005c8558f3f027603f4826810d13961da4021405d88de428a021c9611f8e050c8ea81a103a2392c0218eba80974b5c58c8fc7002e074475d8f3f209a3cfc07e90ab027602440d0810d0eca1df402e404381221d743bf94c70a9e056a00bc14300c601a400b812323a9005e034841912a6339c7e3806309b613140a1812503a2074c75d909d00ce3cfc75d81a101e6428c74b803f01b6005c1fe8781215d005e01c8ebb0122093c02580b300861d7400b85df0272422c13b827304d242bc56787a320b901a66738fc700c6136c85184c5214e0fe423080690342074475d8da108c6427c40c94f5097242b2034cd69036d018e0a18129251a2c647e38e4b011e3cfc82680f90342074475d80d700c5019e22f84692d92428a031c9cb138e15542a6896480bb056c37589ca80b7339c7e34041a116096c020405982224042020c04120850116725803708de428c26880471ad203fc0dd81190eee01648458045161a00fc02d80e1213a168c3e68653215d011622f846f2146134407f81bb02321ddc3f480a9213e1de43d081d501924274192805b0cbe42bc13183fd04760f541ed905d075216d464d804480b706e401f40598d8a086c857803f04c22a42024c0892bdd01068458d6904aa097c131905d20e201048574045a9fa4fe2020d4e112ad00f61fd840121460eb484f403b829a18bc2864019936226d44ca86450031006e26e8750801300cc2ec4001800200ec66781fd034200060008c9718ee03ec0208d5d009220fc3b9858f0012117c00d8d57008a309a004c5910b26000464b8c7701f6094c023872f0ece00246a9803d0826309c221808d1abe31442279522808331dc01e8059199e099c02e804118a200246a992e9089e481c6af405980ba0104628805b1aae309c0048d53007a000464b8059295254142278caf066a357a02ec03d00823144077805b1aae309c0008c9718ee03ec12980091aa6104c02385930b22163c22f84d107ba1f943f587ed0e5e1e843bd808f1092350465781a1038e333c7828d5102960afc16e80532a96341a020c001192e094c63b80fb184e016c6ab80d708d2010202dcc270002325c63b80fb04a600246a980470b2616441d68045297a131402d8c51011a07148e9405b80ba00246a983ad184e00f402294bd098a12e46af8001192e03bcaaf843d00b606840dd8453195d0176613803d0012354c0228c1101aa038406b955f1a46314422494650ea9016e63b81990002325c02c884914861dcc3b68bc3199e5364a828cae8083011c02040458002325c63b80fb04a600f4023845f08de314406b8041811a0714022403d9ab600f466780e70002325c61380410b0a31dc07d818b279101060008c97007a06bc667403d8002325c02380590b26164401e8caf01fe309c01b808f0e5a1d949878c76807b309c01e8d5d0012354c25c8d5f0002325c63b80fb029610546ad804700b2164c2c780e3033233840868c510eca03ac49c874b00a60afc12782392896341c20393431ac100f601e8ccf148a356c0208c76809300042658c96808b164c2c892328083000464b80fb080a132c2c0885e807b000464b81af1ab6162407384050002325c02c84cb049100ee00081af192d002600485910b1a00ec6b08403078100ee00485910b1a0f041ff8d5b0cb6359a004c7d70ede000464b8c4b18ed000663b800919ce32bc0008d53007a164c2c880fd00760744628804501221cb43ed889d00ba357201dc009028600046a980590b1e4b5c262803b0fca1ff487e8d5709b6357420084f70b0247546ad403b8012339c65780fd0002354c01e85930b221f7444e8d5d09b6355c025805b0e5d00260048041199e30442c285831ab635746b38419028e2cec3b08128801301040048ccf0002354c2c8858f0b1a131409185831aba4c6401d4041801200046a980411aba100402c889b0fba1ff43984041828e0104a5c8caf199e31dc0bb812901f200c400481a10002354c02c80491aae5b24207845f19fa31440ee80c91aa20d846298c9e809301642c680a2808300046a985910b1e163426284db0077355c1fb947c8013333c63b803b0012357201dc03b18ee00046a980590802226c3ee87d70ffa1dbc27b9329098a462c657403b8082160c6ae400984ce00046a980590b1a44e494684db01f2028c6ab40018002356c02480090b0a333a004c00925ae49dc081803b00ce358201dc00925ae012463b80390076348c0008d5b01d2098439a85811ab9012600480011ab600ec691858f0b1a012496b92770206018c40f80671ac2098420385da80cf00a40188c1100cd018e004804924ee040c014803125ae30440318d6100cf17bc2568b1726ea1d5c35e94de80c72004004804925ae131463b80390076348c0008d5b01d2016413084070e6a13dc6ae4049809231dc6578063199d01260048c77007200ec69180011ab603a402c8ce724861e6c8c58ccf1a7e3574262858904be1014136880310021e54409875323521b0c2ee8d57009233cc6b0813d1a0d002601d8d230002356c0748059034200240338ce703ae07646678c511aa22c04163847f197d019e0008d5b0012357420281a10076) (ReplayFast.packedGroup 6 0x123c53840ff92da294a07ec03d1b81005e265801681f71a6486940f9921610d2074c6fb15e5039e215936881cb11e405740e38c3a1ef206fc1d7255103763468b4081b30ddc266400d8772003206bc0730cd902ee1418bba81570cdc05540b786b60d5a059c6fb0c7d02c68d685f1273102a6284850b00a5028e6e78df880870c8c021408f9a1a2b32046ca5102aa054c5a24077824a04ac2568103128501d601e8cc118c207f467281a50df21bec2cc406987e61d42033cfcd213206047a34063a61a0c6a02ec1ab18910116340868b09cd010e83283231f3a0c9c84840418e561c8435d8128807b00f40be80eb0186010c022804103aa39d4192930d18b50156715817f1e39011676f817f1be9010e0be81fd02fa030c0758e01007a010c8f78a7f18ae3b7c07f81a1022e1de43e3930d0282316c4be91230cc23caa021c17d018600f4075817f23de29fc6fa8021008307f40be403d82fa03ac777803d03f207447b3802123de29fa01eceef02fa050c0a58f6714fe07f4010c1a109963252002c03d000a010c8084005807a001475d80d71c95001601080051f2e3cfc30381fd034207347e3904d0cfd00f601e8021000a3e5c79f86072c36325201ec03d004242ac6b48581214e015402083f507f6017446a4041804242ac01e8581214e03bc2bd90ad0b06404400286071f2e3cfc07d812f0072011c031845f08de428c03383d501520ea484f8413089e01049fc80450e6e18c47e3877100ea20fa033c0051f2e3cfc07d812f021d018e79f80051f2e54147e3904d037619fa02ac021215600143038f971e7e03ec0d0883f00c61dca020c413049e01040a48052807b00840028607007a015401090ab000a3e5c79f812f09ee1ff4031c7672ab1015601090ab000a3e5c79f80fb025e1014200840907f6429c84f90af2146225c362908b00aa386c08d4055800a3e5c6b48327041e417201ec055004242ac0028f971e7e03ec0978d6923c6043433f8405080210241fd803d0eca0684853909f215e428c2d487711842083c82e8329064e427484587cd0d8a475a02ac021000a181a010c067214e00147cb80211f8e06ec02a8a330b0a018a02ac0051f2e019c8538f3f00aa018e808814b000a3e5c0108fc70376019c8538f3f189632543b2876b098a13443b890a328a2103c286806921164e6419380628043019c8538f3f000a3e5c03b81a100aa40440a581cd039e3aec84e80dd135e428c2078c4b192a1d943b584c50ee214340108069211501560d080fb01ce16149e484d500a901de03390a7000a3e5c03b9011035e16145194077a99a019c85380051f2e3cfc07d812f1d76586c23281c31c9501a60028f971e7e04bc01c804704361b7c01f90af01d2101c806406780d2019a03ac1a1000a3e5c6b4893912e6071c84e406780ea03cc03384c51e7e00147cb9609034219fa03ac067098a3cfc0028f970cfe404400281af1f2d019e034870f00cd01a6a97889680cf54bc03389cb1c9600147cb8f3f01f604bc808806900ea06bc851854d0aaa04343b28d59298e3aec2378ca90a86277a03ad011000a3e5c0d78ee11e7d01a680880051f2e06bc79f80fb09a23a24a074067800a3e5c8568067214613444e589f30a6214ec4b8922916a5019e8568067240e4042033c4190296405407980531be2396411f85ed048233c2031d13520b9016e0dd8140802f06ec66f4013815e28ca002c017112e272c00b90110afe42b42c190ab0b0a429c20c8005028e3cfc09b84b91ba62cec0218d69222604a451f8fc700621b1c36b9329294642bc845876b0b46428a002c0172022018c8558583027e1314009909f080213dc3fd8d59000a428c02d8e4b01be2ea4853806708de03bc4f09545188d019e02d80171d76589ca634013802e404403190ab0b06131402d8013087a0164853844f032a272a02cc13f01ce22b2009c0632156004c85380172022039c2c18f3f112e0162009c00521460eb400b901100c642ac09f858319523aec0098785112e230a009c0172022018c85585832c4e28cc75d80d9000a428c27084c500b635643cc8489016e15dc7e382bf0e260764357937a800b005c8088063215604fc2c184c500b60f441fd84f70ff61ff43f18bc301520f5484f801300ce429c0348005115e2e42034d011087a113c725819523bd001603390a7098a018c85583fb00b6005c808813f0b0613dc3fd87e307aa0ea4054909f07b620040348043000901a612785d70082229c857803f293209648214067898a016c03190ab07f6005c808813f0b0613dc40087f701ce122a031c0172022018c85385850095018e00b901100ce010c0314067802e404409b8f3e80c7136c85184c500b6005c80880630afe42b425c8f3f112e427c05494350fc9018e26d90a3098a005c03388970342051c02d80172022018c0f990ad0f0a12e43f180a9213d019e00b9011146606a43cd8fc680c7068402d8017202207cc3c2878b1ab21e642ba85111f8e07640eb909d1d76232c05b83fd058e42bc1f2907080b7016c03380af00c6019e02d801700ce157444b898080cf005c8088a330352462c7e3405b802e404402d80672156160c519857322de2e52033c05b08be35a426d90a308c211a48538ebb0832235202dc05b00c73cfc22f8017202216142c190a72156019c7258ebb03ae))))) (q (q (q (ReplayFast.packedGroup 6 0x249fc822904160c3c0ae825b20461f2c956425b851602dc071801d056a261a105c6fb09ea0a4401a41f7a41e1392015c02b067649fa015c02b067249fa019d31716e615445bf402b860e1bec639861900d608fc18386fb2a3200ac07a8c9d176a408c1b281b103ee0aea015d5190c3208fc93f802b23aa0aec5e990f700d608fc183804d0daa1b4433c800926b500ae183831f0c1a546430c806b047e00cc02984130926144c01586790c9100ce079854b057500ae37d860d00562f4c118402b806600ac105843b15a508fe183823f06360c7c0a6851704de2fbc12d86df0dba5b8c2d7902305c244141d2425b860e39ba129c009076d092644b8abe848309a41328318847f08fc9e1926908320c1c18d831f029a145c137805317de08c407982410a1a3e141a442418dba531211fc419060e0e64a97823f02ca0c6c11c9193092a1264035854b033a3a9a11fc3072b564d0420c831b063e08e428b826f0462464c9ff94c4847709cc65a423986360c7c137862f29b5087e69580ae843b1afc341421186f60012107c85113a907e62a9801c83e700745c881f300be0394965405f80be2e040fac5452c8602ba02fcb910a1e203c0b0815d015e03945ca8375105622d45739179171e2abc6b591830b9a173c43b8b8d158646f48ad924900be0af411484b907a2087a0f9c01d17222e4c072872b25961bec0f98aaf05160e544bd8b81139614e49348a6f158620145ab854b299d07ce5ca869715ce460c439873903e62e040b2935916ae240c86a852d06d2569a0f9cb950d2e2b9c8c188730e72272c29c870724da29bc31e8b8c803b02e400e8561146102e651e801d017207cc51d40b9817228b400e8a310a9e28ca05cc6fd0dee02e400e888b041e28bc25086bb24f645bc271837d0e4e0f8c51c86970fe61d443c78a210606211c05a8a12817328cc00e8a310172158451e40b9803a02e40f9c7251c8e26040fe8a0d24fa1c7a05cc1f3017228ba0f9c1f5146a07cc51d801d146208742978a390d2e18c423e801d146245bc247865b14560b4487941f5803a28ec2778a3111ee219c3f0854f0a9a54645168a2f1472084407d8a3683e728ec00e8a31047217340fa8a350d3623dc43387e103e628bc8a581f883e7007451d81f5146a189411c85cd111613bc2808a3903e631020fac2390b9a00744458a3b09de28c429785e1147228dc2a686a1145e342c25086bb03e908e637b80b9145e128435d8239146a18c487985b10cce12e44f88faf033a260211cca3b017228bc2808a39003a13bc51888f710ce1f8407d8a37257e08762a78a2c83f307e451c40b9803a02e2107c01d0ffe28c20fcca33003a28c4280854d145d06a62748980803b00749ab8a2d035228bc2aa8a32835306a400e922709461aec2b4401d835207e4a8c801c83f306a42a28a3b0a8628ac5198981094628b40fc8a390d2e4a4c2aa8869145e1fbc35d927b23620df450987b91442083c3058a14841f1be4106c56910b107e6a8c81a883eb1fcc7b541a9835228ecb2b820e835308340fa8a390d2e1bf451e869f0df218ac107843314661cac29d929303f2219c51787e10eb243ac51b917f130207f410e81a90142284c42b8859040d087627784b9188203ec2e69651146907d60fa820f945a28f42ad8a3283eb128c37c81f51456150c2948635100a115c48583c5079212f491e850b07e65af480e805283eb128c37c843d03ea28bc2808c7321ce56840808c910be22f8a0fac1f9147907ce3528a1a814b1fcc382878e803b10cc8668a3914761a5c219922926ae5a745158981146614b40a892930c56218487f801d145e49ec35d837d014a07cc2118a2083e7210c8f58a132a9e2852052c6f9233a0d3c052401d94721a8c2628a331c6a15542ab854d145a28f4518935708665a74b2b84a3245207f42968a3b14561a5c949862b10ce218462087e121fe1734364833103e6007451a80fb146e4e1c198898103ea0df40a891170bd60c0c1a28a20803b28ac51d89810dee18c4b2881bb0b6212e413c821703ea007428389ff142507ce19885cd1472497c38f8a370b9e28d4a7e822d254246740f9420da45228aa0fcc557146507d61b4927f1e7907ce18d927f235a041c31880fe83e31b9c35a8d2e830f11942308ebc8307061c0c18de083d3491c91b8f050102446a0eed4db0641070eaff900a837b078c0df8a3283771bdc310407180e25b0c80c41b980aa3ee20d7c56d13a906a65448a32834b48a44e44195809e0dea000c543139206a402789cb0dd615240d281951422272c00089e9004e06ba000c54923ba12842a481a5133e065450886f713960004311862914120f3490990e31286083418a830b01120014310865b077d00064e089b3084e00040d7c55313010006b0389a10c9e322c1bd8000834b06544db81af141e06bc4db81a5139614b44cb86eb0aa626041b681b90a9e279a0dcd60713421a5c381854f135106bea8c81a9832a27520d2c1951396154c2c58980832b272c2a88543139106061c183050d5631d20b4c71b0d7205a20adc63508e905565188ae5022a2dca0a9c0e503d10506319870c827f04ec01e413d8702207209dc1cd03f904e67b68f6e825312bc1db40598b12016208dc43121cd04660bd88a2822f1eec0ce411192b2009a087c49915bd02de1a680b6821b) (ReplayFast.packedGroup 6 0x167413540238046272c057813128aa151c0fa87132cae0dac13e8b3517220a84513963d15f107d60fa8022844f0c443394131844e2cd4b3e4023966a04c400e9657121e15642ae8b630d76008a1dfc55d13050eee5e28a548773146c2b44395805e188407f828d051201b21c8c73f13950e262c1818d1bb50e16541831a86331adc18c4383a17a160c80f437f805e1d1a199cb2315520dfc570432fa4f61caa0c3c1871d7e11a4858432b8dee0e6c9c38346859b49a419995aa81b70dfc182827f0e7a1f04166915106560cbc06d825f12c50dde2a9855f17150db600e856b17010d8e44085590abe2dfa1b0c50110c5036606c80268387070c7fd402f805e00a42d6806c86af4b845ea8633037508468ee82108693071c0da8f7c868b077c87a8844866b29fc2c0897c865b4c0c4fd43259e8a16047a14319a71a0f8c18c4323862231ca18cc4a921ce0c3e0b1878e818f031c54f40cd8612033217fcacf1a290bb60e0801c85ab0c5c945821485a3490c183831c8593103497b42c186221a0a000c0010a9502b62d680ad0fe50af61c8861684ef03fc1ad81f79216343c310405fa73e1ca40fb805e847313fc11c41f787321834019802b273e14b40ec81f7098a068487b927f152e09bc9ff85850b0206a464a8f7884eb1b7418d41f783fa09d40fb92d1039e4e7213ad509039e34420fbc1fd03ee073c2dc41f7860e4f649e1926903ee07f4811830724d24f0c2ca839327b21c2437a8639078e54fc57896aa80c32254030426da7961ab4b6840c5818a1aa2135cb9114c20cb453241a384c200dc07081a30ce1096e2e991e9048f10e401a41859f6e41640c28e28847f2e446028ac684772c4c6438b0b0a9e2bf210ec26b12dd037606e831a835f2ae48be8ab3151e1aac8ae864b15522abc2ab855115561d6455641a98b0a160478140b78ca21882025c04b016e00acac740b7805602dc183802b009619ac66b831b29b600ac02583070cd6208c015804b17aa408c183836501d2351c015804b17aa408c183836503524e7c33486350cd6546415d8d2b074a013451986d5029e030427541a98cd6179c2fc81db03b22b448fd821e81d30c1c37d8c72816f4e7c0028d2b148d012e183831b047600ac0259239016e06a419e92e71e4e18f431b80e90cc6445c2fe41a9a20a012a05bc307063e0c6c11d802b2b5602dc1b2404b860e0c7c18d823b0056012cad58365051602da025c307063e0c6c11d802b009649a4811958b016f3c9c0d6890d0679012e05b802b1a56012a05bc0b7060e0c6c11d86fb09421d7c34140b7816e049c183831b047600aca6d88970dbe4e9423b81ae816f0c1c18d802b1a5602bc695885b024e280c519402b843a068412d81a9016e00ac18396ab03e600146d7967d0aae271a10ec01d047e06a4015825b273e091c05b83070df613ec10c8a0301de4cf4229924704ce123cac586530a96128c16e85c90439099e37d921101de2474348423f816e091c0d4823f0575096e0d480b704b602bc306803284b719540d480b700561cac9c28a4e80c703cc031422184b600d20d4c3072472391c05b822104da24f427e8219048e09d438c82671e0a280c0d44275844209b427e8307047e408c94d85c106360c7c33c826f001109b601583072d56088413a871920460a4430f93c3253649a432a865b060e48e435c8685009e391c05b802b04ee038c1368493262a45ac1f7426da5da0af401a826d067a0c6a15ed323093601fc12d831e84ef13341b08c0325da117213ad61d048e0c1c91c804f1c8e02dc11f821904ce3c142a58a851466275c1c24267816e086412383072472013c723823f06ca187c07187f9146647b454242478056090618396aa84430c1c37d868304420e241c990230e36195442e4221895e1c6c25d85c10caa14840dd41f784620c7a05bc307191a02da074c307184a0bac066c225063d02de066807f016e09d2066c221048e03a411f8307019a0d9405b91cf0df64e8c0fb40e98df603343aa830706ca408c05b823f074a473c3108267263a0904074831e848f0c1c0668365204602dc11f81d909ca103493f973300a5088618380cd06ca408c11f86fb15a608840ec84e5116a483a110c6fb019a0c1c1b280b700561954569872b0e222cfc4ad849300a6090413685f30442091a0d4c1a9000909d601582ec84db17449ba425b801254fa066c0cd24fd09264e689d3139e274440489a6819b00ac05b94330c2a0cf413b866504de18e439540b780560c1c041807d019a096c148828f05160bfc19b86bd04920484136835b063e3274b7194df24fe052405b84ab2a5a077a136c30705fe0a2c142802b0b2a49fc09086bd00fa052418f95bb2dc6537c255962a8493096c066927f0292051414580e30491096e1838365019a4e7c11f86fb04b60594942875117f619e212dc605060e0d940668083047e1bec8bc831f01d2096c18d814504ce0b8445c84e484cf024c37f84e484b745ec94e84530cbe0b82074d02305aa082488696532a9e08c2066c07d047e0c1c37d86610cb6195493f8145063e03a412d836515a6242c1339179019a0b84104910d066e4aaa133d31f253a07da12dc14501060a14147828b1b8a54fc94e96ba81d31954015927f0e560c1c18f865b257e4434247814502921984041823f0df603a48fc84a1270a)) (q (ReplayFast.packedGroup 6 0x1b042518db50fe61d5c16081990a862fb45d684bf0e4e01ec0058be3076a17fc75683cb1f02271c5a98ddf0a0e2dac67c8409043213e496387fd013e1d9c6258dd087830e844a383a4877f0b2c0cc8b0085ff124c3f841a38df220f43c7409d851a02720abc1fd02ae0cec36d930d227e03cc99b41578da2055c29a83090d1d055e36d86d1077e183419c83b902ae068437c86dd09462a0c3ab852b061207340e581cf05c60914159819905fe068c3938c9e83473e4475c8e3f212e426c0d1906e82af1be40ab43bf8df20cbe25182c08047008c1974001804600021dac023267d06560118194809b008c026424980460922020c02300810e8e0118bf28723008c8f6437b8046212a1bcc02315490dde011853286eb008c89e436f8046291a1b6c02323410dae011898486c7008c4eb4361804646721abc023127d0cfe011889e866f008c9a9432380461caa176c02317350b2e011837a858b008c55b42a18046267a139c023136509ae01189d284af008c5d0425180462842123c02315f508fe0118b1c8477008c5b7423980462df210cc25704a24102109c5f70c020a4a108c023098501e60d081c10e9a084403c821921ce234203cc21103421d3403c84bb040e04f2108c74d24f6271c2ac89ca840f06841df41ff8046152a0fac3b50962091a0ccc02323b9063e0118b92830f008c5d2407592da01d20c1c657121505ae0c18ef10332381a0add2692b560dcc0e7804a82a71bdc3fc81bf0e322c0a0a0c023178e25c429889f2811b1804957406b80460842034c023164a0dbc5be406380c601a4183962d0df631cc1b1801c80d30c1c37d8c7300d20e9429e4069815e5a7481b40638df60c1c6398063006602ba031c6fb060e31cc527405f8b06365a018c7f90039008e02f8725273e00c403186c102d6017c9d381530046153c2a68b628047018c360816b00be4e9c0a980232d2e2dca018c0630d8205ac02f81530062008c01381fd02de0b2c00e859b03d637dc03186c102d6017c9d381530062008c2ac85531349017e03581a100d2018c360802303e6154402f83751d1d017e0b5806900c61b0403581a103e6156c01186cb0066154431986f50e2202344858e8f02ba00ac3a2805f27850236035806900c61b040d081f3004615442dc8e8e80d701ac034802306d901ae0118377003901a6223806382b6018c0348725174d01a6031815b174e01ac03193a7273e00c4046802700462e440348bc90a9a2f02046cb9102d6008c0fe816f011a440c55e406b82d6018c38f93a7273e0504018802326024c842a4806b06ae20440138c9880d705ac9808023030e0e6c64c406396d2008c3948063018201ac11c894c81831adc280867480d7018c011894d0062084c0608f2680c701ac1ba8729010201fc03e806316d2063c0fa860117f244fc1cf93ae83eb01ac5b487290c66063c0118e55129905e603e808106fa05e20c7c6f5064647f20bccc9f0c0259b2031d51900c5056e389818f03ea018e031815b00fa0204011816b00d60dd40b781fd0e5218cc72a86010746081c0bc415b8e522634035863300621bd40318e4d042618bc8fe815b03fd08e6394806b0062084c81e81fe84271ca43198e4d0c5e014c2d9866527264072060c72900d618cc01882131c9a1804060866483ff0cec0ff421386761f640ffc50b044e1ba42d08b4883eb1c4c0118ac3031e008c0fa8b810e521c4c1098361006507d60c7872903fe084c1b081f4842700c48cb8491105107fe4c68aff03eb1544057418f9722008c9fa416b82d6063c4e389d510f632320b5c9cb00462e0a012c0250b0605aa0c7c023058a27220c3c031031d04c62a789c4815707841764031906e35540558023006227b2055c031004602ac0578153149d02ae4ba8725004600c401940698aaa153c5ef4061873249c2018c03103fa25d41bc80230e4a553c055806906160c1c43d83a502da0182055c9750e4a00c437a884700c501a61bc954f0c821f3c4ba872500621bd419b868300c601a424a865b09261a44950823904ba19e2034c03106f2553c4ba87250c821f3c1d29269004605bc09e895503fa1bd419b874500e206dc0854063804608da030c955023100c632080ab0dea18841418287066e25d41bc8031190a018424786610cb6124c15992a10456014c281812119c61392030c0ab006225d437a86410c420a0c143925b02621c941cf8c9f106e0de423987450616018426c8071072101861bc96aa80631bd432080ab0c420a0c143925b026225d4392839f06f2008c03486612a5a0acc98f80310d0e018c03081e280d31bd432080ab0c420a0c143925b026225d4392839f106e0de4011829700621a1c034894b02465aac18d8185a32658aa034c6bd073e327c39184dd09c201a44e589bb00e207440c34069873e327c011818480631bd432080ab0c420a0c143833724b604c44ba8725073e327c41b8379004627ec0348683006221ec4c98185830a08fc11d8567054208d459641318156190434440ab906e0de4098883b24d256ac066815d02c207640ff8089132602ac1bc86872566187c4ba86410636084c973827327fe529c33c4131906e008c0d089750e4a07cc74785512cf9008e59a81f5067e008c09887132cae156c5e741f58046595c3138b230ab604c2011c1f51652008c59a81f50262) (q (ReplayFast.packedGroup 6 0x6f455c415b82b605ec1be86090aa20e320adc15b13420b143898ab514ae1a5c1f487af035d056e389832302b50c4e4d08aad0a720b12171c3770746272a151c0290543128c3f9429b8df20c62129c4a504a5023601487b8805b190c016406f838e01ba043c087011909f63438e7c8237107c08d427b894e0e22139c1a11929039e25280e6825310dc094425586fa36ea128c6b7069500b6016851884931adc20842438c6a188211ad2290d6e178c189420f89521adc3f9403183be00c2024d0e304520f3431d8ac100922f3418584a70e86042a0f0c20f200a072474d41a983523d4c2c18f0080f301e40f0882d0e421a1c11a81452e6908d6a81872080f301e400e42338d661aec635420f836a5952106c21b0f8a0b8a105ce150b02385a0f6c51f03fe08dc22694fa814b19dca8180a483831d3405c41bd8052461a02fc05f1511036e06d85fd0fbd067e12a825f2095028e0518a9d0aae2a4a0cac3bb1a35063e36f91e083034eacb064175805e22a40ba41678c3e0b820aac2ab063904560d0816f022a00a43904115834204541918915012605b4080812d869207b208ac1a122d655840b781ff12da18d452782370d6e29343a1820a82231fcc16540fb894a129c2338072817302e44e340dba4ea08bc9b283c7050e17a205cc0b9111a275205cc0b9032a272a065c6370caa0efa05cc0b902d209ac4db86f3019627144d389c30c561084979925f1342273c13f864f10a6163c86b40cb8196272a05cc9cb017215544e240cb8a9a069205cc9cb0e4e274427986a304d60a6c01381ab134218dc4e1853b0c5631042a685cd13924a840888248814318dc37b837f0375006605c872704d6036c07d80190196268410789cb022a05544398c590e7227349368715074622644e14019841e272c4db8199003204b429d8531132e09f41a187d310f202840aad17d0ab6279207dc0db04d602e439380cb1342083c4e589b701f6066400c812d0a5a46cc87589c7032a10cc87595752d9504b60c089d481f7036c05c87270196272c07d865b02e202e439380cb01b6268414082f7068e0e84b4c910d104903ee4d0828115920bdc31b8295041e492c3778d8b03fe03ec3e58967104903ee22f8d711b4e34cc1d084b704c2068453c8c6081b702e439380cb1342179c06d828101f64afc56489ec81f7579c05c8727019626842f380db24963a9c20680fa822b02e439389d481f71be48e5820c81b702e439380cb13421efc121826b13aa06644db89a71396060429691b30abe14d44c040cb84d6032c14a86c1136e269c07d83370c9a1aac8c1887901b608cc11a87bf139d03ee38b87d310da21e4403918314164db44ed833f2585032e10789b70332032c07d89b5183e265207dc7170fa621e48c189d48197094415082730c9a59ca05cc06b2a3218dc14a89b70172268413f86c1070e269c4ea86ab2306193443b88790f5a036c86d8235139d02e6246806b0c6e0bdc622885905022094aa7831713e208948fe81f50b5e5a443e59519129902860d289da80ef201c92280fa80c30c2c18483f3075a1752014c6bb0172004c0d080b90d761a1c0fe811500c201dc096918b00fa00a496480cb0379018635980b9022a05541b48061034207f44e58b91031e1a5c0e08355034207f40e081510ade15945b38b8110fe2b24478854114de21ac0508783033e06d4441411580c202e457381150d722e3c0d081fd1396059c35d8719072e2abc11a827b09922f847c3911d1f4909ee6a38a0c82ab1ae405c8b8f15ce068403086bb0d0e48e41af929902aa2aba0c7c0b9031d059e13d80610aca02e435c8b8f04f6068435980b91722018435d869d0d0a1bdc1518b81031e2b9c420843322be04544e5852d02ce462c43f862b1882215c2e78a6f06de2e340508631075637b2151c27b017201842b78b6684f702e435d80128173018438980b9127a0364b4d40b98ab202e20cac5591301055697f8f7e80c3018435d8b7480c30f5435d86b316f6018453586970d0e0554555923906d23194435878310d21fbc9648151138e06545a991b1219e2d8c14d801c82ab0f5435d806114d618b43598b7b0d2e1ae45bc8ae304f605541b48c6510d21e9c8de88fb2ad617345bb94fd042e0a8c0278b530142271a0aac6bb00c20f541b286bb15c61ae45bc8235057e018453583d50d0e1c641af92ff02aa007449e80d916e6153c5b141558716055482c436594d600140aac371138d018635d86b916f22b8c343828507ae2aac11a8637184a0dcc030927106ca00746a3871922523e1c2a9855d280205521ebc39718110f5635d823887934f6c03543b58a7e4b721c4c30b02150cbe35d86f709421d443c7841d07c647d423d43138dce00bc37040dd863603740a395e4843331ec93441c5864600120b5c16b1c0101be0e2806e840f081c4e5417791fe3e9c0bb817b834207ca0bbc12121962a142c08c0d2191055e04481fe814f07fc25384a50c861d1c310402f8e4e00ba03dc191071100be37c86d1065e055c36886dd005e0aec25485690a4500be03d815706720cec37c86d10dba0ee40178859014e0e7c64f817702f601c430c8661009a0c4c159417b993e0e7c4e5817b02a21412053c307014d05de1cf8c9f200a425c2c189cb193e0e7c8028f3302ee141203dc15706721be436886dd0db6) (ReplayFast.packedGroup 6 0x1c7485e8fcf1f3e016c85c8ca908de4e0456140138156016400e81e701d6004c04e80b306463f3c7cf90bf23de42f400b8e5681672934009409d8e3a293401140138156016400e81e7013a004c057801d270e06f405980eb0afa15ec8f790b51f360b2426890b2816704fc05c401380b2007404e91b70156079c0098239020604fc05941038a622dca059c01d037a02e2009c0590025027602c801d016652d404e80ae816702ac02c801d03ce04fc4f6801d0c1202e204ec9ed0282155c1bd405983420006081810500b207f4092812f0002051c0ff809d160612748fc844f053902760a380b300b204bc09281fd020600740a981bf149e07fc25091f90ea22b2c030809d074d054e081814703fe04bc0928059149e08dc25091f90ea2138c22a8061012a11c20a3c105024a12f4942894e8003040c05980b9024a041402c812f0e860004942413d85960c6a000c0b903fe000425084bf0c862b2c2278152825f02cc3438685027a04bc05981fd141a1c641d0412f8d0a1a1c059812f027b02e435b89430b2d04be0fe801d037e1a14343812501660414081817d0cf207fc227829d027a127488b85370c0504960828059036d02ce09287f3024a01640fe81050206007401480b303fe06dc33c8455089e04bc14e8237071e10a41d28b4a825f040c0828059024a02cc0ff81b70cf211545658689000102ce9818839028e13740598b3a824b0414250894e80eb195413340598dee040c11b80590dee040c00e88d1091e01d202cc6f70c361bec082810302e2272c0ac8cb9149e08dc262845f274211cc26d8cbd0fa232ac02c843d00eb07fc1b18074820b049413d8103003a07f405587f9020a04bc37b86350d4e1f340d982cb03320bba0d9c1530112089489d415388b220d4310412f874202aa092c103003a07f40928105009e293a082c1ff020904962508a4d024a1aec3f9412586463baa082c3631f65040e8f4810303fa04940978433046a2a8c191410383fa0494219801d0206041430181bf02a60e82081c1fd024a040c21986130ba61be400e80ab0ff23bdc51482dd036610940dc92c9064657042518af0837310e4165956f03ea20ba0d9c2ef09764aec0cc412f8872174c1f981fd087210cc09781b303720494367868e83730074990928706a106ce0978a4d154607f41918124825f1be40db41258df204940db8eeb003904960818d2b1041040e21992110205041637c8125020a14940db843309760a8c03181fd28e228344e5812f020634aa092c5d3087200d492081252272021409bc42d08720fcc18e8bf70421040e216801d25da47543fc8125085a4bb400e91d50ff206cc09586f9020631cc09b8c8d064506ce21692ed025610b437c92ed0c7e10b497691d502fa1d345068aa328e104de00e842d25da47543fc812b22de081a097c53d1dee47a490892e081c704dc0978f748103187c93580e308e501be0e4806f1d0a06cc7ba4043837201f4a5c804301e603ac07880d500fe020428f851d03fa0684057815f02c60b2c1bc803525720d0409493870de20fc41db84b903960ccc2aa8b530902476a0e5c1cb0b0235da094cc9f039616046bb8ec5064612e43df812927960fc20e5cf9920c23afc8398b65211906e602181fd06f214d2021c0eb01e201fc0ff8363037205bc0e5884d015e0b2c95c83410086228441341b9817203ac078807f01173cac73a8c5b01fa0b1c165837901160d040dc428587364ae2083c637050a1bec04d8620811b0dccaa7808c812f025c236952c81f306f419140d981b218dc1b980f924c60b3419140f981b20a141b9902305ee02341cc8322811b0a141b99023011a0e9206cc37301b2086407c8adb24fd03e61b98bd281b30dcc025408799d6160c6d1403183fe147437c8682800b00c4002801d02d20e7c06c86c5196e021c32982811122063c24780f903fe12f207cc68b0d0a27ea06cc031000a00740b483c9073d021e018806a800b00c40d08cb3140606840028653066e099c6cf4005834200c4002836900560e749ed8198800b068465980311dd6068424a8031248e4f6c1b0800480630bfc19187190dee1954330848f00624a0c9ff8087003a0364013884701f211bc23687cb03b6139419f40f986461bdc06c92830e32077c07c82c1094627ea07cc6f72506077c2d68027108e498c27a8035262a0ecc3ab82b2810f06843e687f90b5a03fc1a7802a80630bfc1918655006200ac0de834f27b2007413387f88063020c17f83230e321bdc32a8031065e00741ce87cd01f2021c3548cb30ff2041c646432f8dee009c423832e80630bfc19186550dee123c018846f08da27bc3e596b103b6009c19fc28300da0972136c7b50f661e4400a8ef517e23bca12ec0b907220d8c01e403185fe383c19187190cb609a42e3865528d61bdc249848f04ba4f6419f826d13f600c2136d57504d90cfe44281fe83c348a454640df803a078406f85aa85b7007404c82db245a3a0a19bc6530f99064e7988193038e06d406f83199bc63dea0c9c1931e61072603781b5039239fa00cc0b90d6e0062162c6db266d031e0638a9f11262c820d7d4d721d243ca0bdc5831e51056e0ad88550df60c1c162886121a206bc1be817b18e62aaa162caaf058a268429f83b524da295c31e8ab082f7056c42a8ab90ac61824556415b82b6)))) (q (q (ReplayFast.packedGroup 6 0x36d4382800103fa147c25f8859079e0d840cc863105b606ea004c003000a48a438c86b90d761acc34384a30dee4c84707800926ae489c260881105e64e92004c00106360c7428f89ff06c1001600285290946457c00180290d7602e435c86b30d0e1bdc000852b01ca187c21c800906d60d1c391800b03c6025c06793210539002e98094412c1a2a2c0a184bf0bee0c74a6f95c080135aac03c4005800600a435d80b90d721bdc002851f002200240fe80df033218dc1a3890b00190026008871f00061acc343815f001201040a2831a8013000c34386b300521aec35c80050a86002c00896ab01ca02e425186f703ca0c7c18d873f042e4434137833123264b9c70784bf21d20f3c00483472c520a7c8858015079613cc03d8024802b2d4c5bc85a516ed0046002871f0a3e000c35c80290d661a1c37b85a70c6e0d1c4ff890b001a057c00a8011004f583418e40158082051418e4011800a147c37b871f000600a42d389ff0a861ae41a386370d0e02ec485800d093e03940d0824d055e0a5400586bb01721acc251850f0e26079418e8dc923264b9c707949f2c5204d425f845f053e0eb47c08011194a00947bb8fff16a615e440b88150bbe005404f8dc6804b3fa480c83291ef100467c0813503de160c5878c81281a0bd405987b503161da46258df2801b00a435d86b9003a48b4ae381fd03d201ba005c0050e3e147c00180290d7602e435c86870dee18c448581bb0016007491695c703fa06bc00685a7068e0204037400da566066406f400b800a147c31881bb0dee242c00186b90d7600a4343815f087e0b2c013831f045a08a401a82212616094a002c0030d721aec01486b30d0e55d4002800b093e5884114861f29fa085418f85f504960cac165400b817200747218192800b36d400192292aea45243fa40038dee128c00186830c620a842b48309061606ec21f8005052650e41ca4005800618c425186f70ad206ec34180990849000e25185690a5600dc00280030dee128c341830b06120c0c2b487f3098212fc296854309de1c84a8c871b06fa598c005800d264231ac01282950c6e21640dd8277291609140d080e500b20aa4157801100b601a4574829f15c6134c2aa84cf0e92091a008cdb703422fd400880771bd6062c7b84077834209cc62585550eca1dac6ac8793298e387c5f88e2480233c8c7898f0b1a0a0b0c00840699d0206846ea8ed700b60c9c0348f111dea3c646828585281a100c78d865b1e3d01a61398c4b0eca1dac6ac87b700d25bfc7048e950aaa3602034d1f31c45016e02d8bb100b636dc76b8d0500d204e413682f080d3062cb7f8db11bca25746f3405b9daa3b4c7358ecf1a2e3b4202cc859052a3b5c190880b055a37346db825f00720bd41b687b50f861da48918059027206340c88dc280b3312c1938cfa80732dac67c8d21064e2bd2012c5a72359003637b84a30fe615a4341830306120c2c00184c10a5a150c25f84ef2a321c841be871b0016598c0a8800509da0f4400685a7235a0664190880b16d6390466a82712b9233e46ef832714b62ba4314859f004a173c575402595ba495411f400d8dee0c0c184830b2a321c841be800b02a218dc42c80a10376242c4c9811b04f2003455a8b9916ba2db4597867d030d003600682ed16561a5c484400d801a095c11d86470b7d003634c890915aa2cb440480c6801702e44db89d1134e09ac4e686a50d2e276405a8c41132e173c31b8859139e242c4c9400580061bdc25185690fe60b043ab84c1097e150c2778181029a14ac39095192cc6063c0ee91931c1e50cc134849d2b92334c0cc80050016274413589cf00ee2732005ce411b9a002c6ef4005800a2042005cdb90b0a0032001c4a30ad214ac25185690dee000c00580b70e35002e37b84a30ad2000c310868300b2002c01c87f30e362b4c01280b880734e3425c91a2804b128c2b48037004a489c25c8be6806f07f40e78720804b18dc25181110fe6066432b85691c661c849138d4709724dcc5d68b6b1bbe37346dc80cb0a0e0f2c02382611609000e37b84a30d06016400580250e36027437b84a30d060c2c1848099006a0f0c30a80590ad21fcc07f8721244e0684a1c81db01ca073c0ec84b9049a0a4c1ef80b9262a1c9c28786f70e26016c330849b232636dc6c98295026a3aac0348003031600dc2788baf1cca37cc48c8e5a806f00e48d4940d0eee38c2001cd9302f60bd43da87750166377401b80031bb6375ca3a8dc2816736542788f5880d3364c14a81351d563acc7ff88a51eee37743a08b7b00d2205c0e1857905523a9400a8c7880b74cdc0d482af160206340cb820a804b1bdc251868300b2002c04e830b0612026401a83c30c2a15a43f9893b00b60a4c14a871b0e4e197432d94df293e17f403f8083049e080c07f8721244e38cc0ed80e503b212e476b8dc91d5606a401283df017247247fb818b11b1016e25186f70d060c2c3f9805a815731ac2fe409d8c2a1bdc251868306160c243f9955100b750e407f405980c21f544434023802602ac011839103fe10e421b827b006a01640428149026d016600081e7040202aa011c0012452079c011951108de005c05780590b023e642658273064901660578f9b262e09cc7a24023929a005e055801700022bdc0f340178002293427281e70046) (q (ReplayFast.packedGroup 6 0xa9c0be805100061c9cac781ff2dc61264227866f169217ec0544051873e327c5a540498e9a004e013861f0c3a54649ec8049184a0a0c143885912260e7c64f806d0f7e004c0678067017a0e4405380e50bde0f14073838528d253ec8b0879680270124141861f050e01b4013861d10b254646128c9f073e4f6448989ff054e01e40728e2f063a03140098e75018635bc1894049804e4f64a20861500a20b2c147829105160c1c0248a5901ea199c079952f12a618bc9ae810b04420c7207ac6db0be2249a028c02701ea546405e805100c249fc01582c480c30e7c0cc8b4280a3009c00095190c3e1874af4828d05120664036808f072201cc8cb8385129a2bfc030805081eb25e452c93a906360c8443895e481cb4c3436d80f30fbd037e33786db0fbd033e4bc9296817b2f543e2952f183901e630f861d13fe0a9c5ea87c52a5e089c18e4049851e0a2c18393d914b253143e29038804f187c30e8049004e01e405e80d905060a1c42c8c9f0006583493d9301018e5aac19082ad018a1ac2063c61f0c3a27fcb1a831c817b02f416580c7000206f4191816a818f02f4165828b052201e4024861f018e033a06dd01d0601033e1658001040629640de8391028651c481e8722818f01e407880f317aa03e400040bd80f2012494d81992d561a1c39081c480f31d3403c8099859600040de8323141901e602480270c3e187406c828710b2327c001800103c61c8403c868713fe05f418e81ff232606ac0674049817a000402480c70e9a0a1c001861f0c3a28340be871903fe029c16081ab01321e3c00496c901cd031e02482870506000405e80030c3e1874b0680c713fe0a9c18e80c50d260c2c8c8930117fa088a063c61d0c3e0004024960d03a60a1c14180bd00065aac190869306160ab406284bd27b25104980952f17d2036a062c30b050e187430a81ff00c206cca978796809302f400081bd00060b2c0cc806b0e321d34047960d27b207fc8d68c6f009254bc66240bd864602ec05e8c47048201aa05ec61f0c3a036463440bb869a0e7c14082ca804f3f2430f861d064602ec0008721037a1a1c16589ff004e2d2a05dcfc90646003430a811900ce58349ec81ff24f60c6c1908c6f26020c2c1848cc5097e06b411883c507a5019e6df80670312066c774401980323cc200bc39f193e005a05ccd7502b5028e1728d75014502d60ff816a8167327c1cf83828157327c1cf91588143213c6dc409f8dee1b8a04ec61d2d1a0b7c27180bd043902663418061097d010e0e78181008647ba04bc35318e502560ff91c281030dd44a6407b931e01de0728001000605ba034d37f0db24dda02fd5c10db24b8202ecc690331016e37c851d061d0166005895507421cfa012d18b259d00660da81c70631002e13589cb0016155c4e38025139201644e8820f0031016601289c91396002c38986c10d2e165c45a81a5139e270c8bf837d088a0a92012c8750017275402c80030016016c4e180590032275400189c905c602e44db89cb0dda06acb0389a7138a26846bf8305084e193c13f802521ca1eac4e6405b80b200644e889d50006272405c89b7139618ac94988690aa60074b0389a104fe1e9425089cf103604c202cc9d51396000c4ce89d5000627244e5961503f101065ce831a802b01ac1b0804a8023407466b866a801f0554b55400d80060c8a004c00d037a000c37b800f0d724e1ca1c801105960de431b9551140a077c020831d061600541b3964f2276002404a869517a20972020c315263e27fc15884d907610046001831b06421a4c1858309263e21f4ae481330ca21974b578b9d0b760f9c0e0400f837a0394a8c80030dee003c18d832106061a1c390943906fa0044012819d0e9a07fc31a89fa804b26dc1d1826b132e331c4e8401186120c2c34986870c6e08bc5ce874d0382077c27680c5074609ac4e68487068a1452007c1bd001a546400186f705960de431b800f104a0c74343869306162e740ef80152c9e44ec00880950cb60094067807f087e501a012c1bd000606ac3a2825c802b18dc157841d108900460ef8825037a000cb27913b0fbe025424380ef00ba13b412e400f837a0b2c31b951900061bdc11589ff055608bca0387df001e1c641cd8a05012e077a007c1e51812025a006c1bd2a321bdc8b7871b24be1a1c18d831d059627fc155822f2d1e4ac4055400b82de0002004c0972a5a02545694005910e34a4310400380061acc35d86b9000a1c649148009073605a4057800b04664c8498088111852485c18084b90c6e49d4a0386628017000c35d8009015e001438c8169073648a435c86b30d0e002c042808325da372c69596ab04362f5c18e400b800600a435d80090172001438c816924521ae4359800b141a51049ec8a8b227e372a005c4a3000a000c38c80090d7602bc0058029017205a41cd81a124521ae435986f71a8e147c0ed8163039e057c10f800d0022003c64d8e5f040a593c1b040118cbe50cc3aa865921e606b49b382a706c1003e007841b2cfe01aa007c3f10b9655bc035400d882604d424d807f01ea464c125805f001d002e29281cf1509002600180050e321aec01486f70012002c0958db5073a0074382800103fa147c42c836103323a0c8a982d913de11ac972400b8012000c0148005073a48a425186f7010a) (ReplayFast.packedGroup 6 0x5bc4b6801d00de024c0d180190a3e008c012807b070205d436a873f059600b4b3f402580460004009816f003a006c03780190a3e07ac452802511061cfc77e8f75062e011c7ef802d01c641440708259004d00b6000896d2a6a0b4c56282ca804f3f7c0328001243a0ba414c878d128a0afc7f38f05052e0b2a012c01312a9008e000801302de007400d896d00de006428f91530212571c04983f3014a0c74165885905522b24069401b8002004c080801b059618dc07f401b80b2004e00d8013064600044b6801d004601bc8c580970569008e00d80130646000400e8025004e006408a8075000225b428e851f00461884333835d15e1009e00080930202473c472816d00fa0a2c4489544804b000404980130646184c31a8651004a1e6c0809243231657949ae816d0d6e013429140258c6a18c400d80130646023400e801903fe2f8c012838f110603442b881e0804b00044b6801d0036004c1918635003207fc0178ed70c622f8c28e80750cae38cc328809303d622947f680250d9e02b2012c1eb20a201c425f902d057a4ccc70c91e4804700044b695350cae1ea200dc00106b60d641a78013064625b400d8127033a07b456983c1016e013436786b70cf20654999925c803700041ad835900260c8c4b6801703da2b4c1e0847703fe25040ca401786fa045a009c00100260d3c0254013a3860004025835524d20c1c4b6801d122a04b4049879b0202009416891cf09be05b44438085010607b40fb82110c62094c1e7400f860e00445fc9294801b0b2c0ce4001804e18dc00b800d000210ac1e284a52776069a000c02d001a009c00b81fd043200fc00086370026006c1cf81d503a654640dd950104f6583422583f3001e06ca00dc02d001a009c00b81fd04324f64a20803f0c6e004c0118c9f2a3206ec93d960d085e11348978e452ade006a011c01300020034402801728820144011803d07e60fb49d183ea80a3009c31b8013000200b4006844d0c4100f60068027002e07f410c80130046006c066822506f225e43a74023801a005c0fe80270c6e004c217950103764eec0e891ef0045006e006801727b2510400083f3006a035c972895300364c049d491ef00be043a016c00d2afa00b400980270c6e0ae4013801703fa0864009800d005a00f41bc80010486022402881d304f5014600b81fd27b200fc0098027001a00b401e8e4504320de4000824301120144a8c944124f61c8480a930280a300b4013801703fa086401f839f193e018471783131ade074413d403d862e1d3a016c017004e4f6401f89791c8a55bc9d4800d000200b4358400d802e009c31b8013001a0ae44bc8701063607fc1ab868700c2019c38d400d804e005c0fe8219007e00f40ff8003073e327c006913f2752050c011400d804e005c01e81ff00262b2454584a32882000431b82b7045e27c48f484a326d64b8425f86cf001900f6013801703fa06849ec803f052a01441ab803d01fa0184a8c960d016a391462d806303a6019c795805518ba067c44482c30122505c1784067804e005c0fe821900c201dc9d486610669018e00b81fd00c25464b06803d004e08649ec872101161a1c0074061804e005c0fe8219007e0e7c62f4051804e005c0fe8219007e004c0018ac9226e0e7c64f8a8b00ae161c98093a900be149a01fc0170002009c028801305ee18dc15b803f044a080c3d8814304f5014600b8013004e0bdca20800110b218dc15b822f294e00fc8f78210807f009c31b82f700260adc00b81fd0002216407580f305c20a1497095c1221a179c19140018df200040ff8357198232240bf8c3880031bdc00b8027000200fc17b919700a20c8c0728bbd0d161a042808441008a2b5c0e9809c80a34f64a20958f2a5e254c0228bbc807f1bdc37d8c9f073e31f4658817f1859005e01380012b56014401f80610c361a3403180670dde465c2478c8508e6335c4b78171015e048400b406780c200fc0338323191d019e030806300a2009c24680df177a11042f38afe80c7018437c861b07220d5c4c4406180a20004013863700260184310964b056e05f418a8225045e07fc0fa825b0ba60ee4085811f02464c6c33d92bd29822832030c17d004e18dc0098621085e10ac1f98887100a00fc028844d08962e5c0d98323129a12b4085876125c900fe02880272b5618dc00986f72a3206ec03b803f00c210bc21583f302fa11346468b3f03660a745f294d5094e4602030c00300c5014601395ab05ee0144001806100c707fc0be40618026009c31b80012b560bdc02881bb2a321bdc17e81ab085e10ac1a283f325de05543a6403f8026000c0be8b9703fd009e0008027007e0b2c42a806280ab4a0c722805518b900fe01382cb00c20c1c009836b00ce0004191960d27b220340e981d51c8a29640ad803f1cf63a2c01089992602131413940678132009a030c1bd0001009e013874c809357ec4a64027804e54649ec80132546066404780610092019c18d91ad0d1a18c42f886212bca4ea4a97805e80cf25e4986802f0db603cc68f81fe8093009c9ec8013016206044bc930d03f603ac75682e0804f4f6400992a303320714b0696ab0dee000c8d6830b061218c404781570c41004e009874d0092009c033872700c60b2a033c0131419012600980270c3e187461288590092))) (q (ReplayFast.packedGroup 6 0x6f47228307064631cc3df86e7129a131c0ff9302803325e432b8001000a1bec0c1865d001b07f40788005000208640ae81cd060e49fc06d831d203a0d5417382090441002600286fb000207f40b281cd037a0c1c1918c73176d0016006801d000a002400080190036184430d86810d161be4246884d0dba1b6c00f81710cce02bc02284e303ae11dc01081ff16221efc1f086011b11008600d861b003e0004006801d0032002424686dd02e202bc02281d708ee1be408081730c221b6c33389790d0256640ce80250041007e00d86f90d1a1a04006801900120bfc337802115160134012819c8037003400c801f004e008c0028009000218d400d890b005e221c53e866927d6084a011c027003e003400e8009004600b40ff95d30a0208d2016c02311fe0022011c00d0032007c012801d000a000402b8023033a06c409d913f0406236c11e85351299008e00f800d00320094aa78199004e008c00e8009000207fc017805b199a33dc0d8813b0419009e00f800d0032002417f866f151600940ce81ff005e225a012c2cb062e209200fc00d0032007400280090002327c1cf801f05fe19bc6018a8b275e3cc439f86b7062200c200fc00d003200740048023003e00bc0128941077a09f43df8027053629a2013c00d073e327c00c81810e7d00960068019001200bc1cf8c9f0672007400280012972015c6d48181031e4ebc335860f01da0c0456496308047003400c801d000a002436886b70dae1b5410f913f0cd50086004800d00320ce4000884d048a1efc1cf8c9f03fe3cc44a68ce728820604b12401f801a006400085ad02e6024c04d847700120ce442682450f7e2bfc4a6401b801200044a589fb11521b5433140198012006400f801b0ce61974af2401b803604f200fc009003200943df801d003e008402b8001000a008c013802d0b661ba499595e501960c7418d866705960aa487787cb180500b6077817900e1009e00e8019003e008402b8023000200146c34023804a00040ed8022804b002401285fb04ca579418e4025801234bc2f381f080470e7c00482e12d2201ac05d83bf0636196caf240218012000435b91430dca19442f382cf0cba00841cf81d903b6059c5ec40218012450c35b86e50cb6197400285b3000200840eb80f6804300248a180050b66179c0f280bf0491007e00c801d000a00240008ce7036204ec9ec913f040603cc00f80af0d6e47fc8a1804507be19444fd401f8342002400f831b2bca179c16781790395007e1658379239a0d0464f81ca80330074004800100320b2c280801f2a5e4ea4021805f08b5007e00e80090032140402b8001000a52e41bc82cb0342007c01086f9093e147c28e8859193e0e7c25c8543275e0edc6548e0b052e161408e8f7515ea3bf2010c0090a02020400fc01d00120064280805706f214d4019401d83fa004a00cc31b061200140048001034200640ce8ce7036204eca9793a927b214d402f80690e76327c7228357185d0066000800500121404a5c81a100ae0c6c00e81ff0612127c0108ed7075212e418587c902c6179428480190d1a0c84405801f195207941cf805d0c02553c8988038803f001400480a10b0a225c36c8ddf04c6008c0cc9131003d008e2fb87de8043000400280090a0252e428481b1027647bca9793a927b203540348e450251007600485010a86020200cc0090972144a002c00901060cec00282cb235a0c6c2f8850b2bc9001631b800d000a0bdc64f93df00120cec00080190cba123400e814b0da6006c4fd86930ad20abc39f401d8012001400c865d067619cc00d4019800a002419d80192bca006e18e82ab063500662858008800b0034004833b000a179c35a850b0dcd0036a8c8008800b00242858005002618dc004833b010600040068057003204040eb81d92476327c05980712176196c3e4932b2bca03744ff831c8033002419d814e801b002400086b702420f7c02289fa800b002419d807d0106000467381b1029604ec0fe882d1a5e068412a8c552ade0014124884704a10016004833b034220b412a8d7718aa18dc02b81cb0af6028c617865b26ba57941c2831d0552001459f81fe80130004004800d0dee000c01b944127b2583442686870d761ae4980831d2d560b2c1558637045e27fc485894b0bfa570400c86b0801b0024006814b2a5e0c8c89f958f00d5003619180010012339c09d81fd00d6073c8e68c9f1e9642f40108f9e80130024191807b00d6006c0068a85010e02cc17b8281104a4f6c42c8b97045e106ca538210801b00241918897001a01ac00980ab104a4f6c18a822b045e501cb0985bd1585006e0358c45015500360048e0f064601ac0098001112e0de400686f902be14d43e488590155003604091c28013000437b800302de00340ff863512962e740808c8d0036126424b80190076002200dc00d000600040ff8635173a323403b801b05960efc707804080370034001800103fe18d45ce8c8d0dee252c084810113f605bc0d5801d0036087c56587190376027c0c280c6803b0034001800103fe18d437b894b020227ec0b781ab00824de48c9962b0e32225a006c00100061bdc0068637129627ec08086bb0036000c37b8001001a18dc196401b8002000c0b78e0f001100660ff844f25c9004e00983a10036004c00095c7243a) (q (ReplayFast.packedGroup 5 0x59437d894d100a0252003c0050002002400181bd001a0c8c0b081a1000e00440eb800f09ca223c009400f802200040018005001206f4006832302ca05848e1800503fe140c27f810d001d004600680010012001400181bd0646005402581e50022135c7c281108023001437d8307000600240068001037a0c8c00a81e509be044c4a8800700960d540ae8161034222d400885d505aa415430c801680230014000816503fe0d5c0bb4007800a00040048003037a0034191804b06aa005400882fb05f2001c4a882e700a60cf41f08d2e802f002419180139a5607ca003c001000a000c0de800d064605940eb80c9000e139445a914123f1001e00491c3000a0024025800103fe140c27f8007001d00460008005000606f40b29157158500360028001000605841838009001a012c1aa834f00221c2c06091fd0a0201fc0fd82d505f659aa008c003000a06f4057800102ca00ca006c005000600040ae81610022004c3f980170cc20064057801b000a4f0c006401b8cba195c00283070012006c28585090dba0c748b193ae8037000400287f3167a0bac1aa816500121bec3738b3306760c5c0ff93af061a57ec16b401981d2001200bc005060e1bec6398003000a06f405780130fe600240008165002e196c36c8b3303fe0e4c02440178006001405780130fe60044004800102ca0584183801700e600643df9347263e199c31a81ff16661b7418e4019800a004400180090026005c99b90232b8202bc3f9800102ca0584183807300321b9c59982d5128e07fa00cc0050002000c00987f3037a004400b81650966396492e894c802f00143f98001001219540158b3d05d6005c00c850b0dba41545f793ae80331b9c3378210802f0014000802b06aa1fcc0b281610df612d42288413075e1fc437340138d0a1b3c25e86cd0da21adc0088005000606f400081650df607fc0098355100a2532009c635000a16549e1902300564d9c1e292eb266d00460028001060e0d3c13a8001000a000c0ed81d9037a05940088a4d1eba07fa008c003000a00041a78009037a0c1c37d8c73057500362528034800700240028013000600a402781ff002e1c82004c001036200140008009001a004400c80f1027607f49ec8219193a0c04183831d05ce44349b89130803300240068011000a000409d81fd27b24dfc00c4011801a00240008ce7000a05240c081fd060e4d140b281bd00224a0c0fd9441227e2b448fd894c801b03cc98680050df6000400d865f0cb2242c006401b80120014000813b03fa4f648aa80199c8a02e2004c0050df6000400c80092a5e03cc32d813b03fa4f64986915502ca) (ReplayFast.packedGroup 1 0x58005000630c400286fb0012000c1b9804b060e0364000810701f62a0a001c003000a06f4003800100120034191804b06aa00140de80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37036 : (runProg 6 (evenMask 217) (s37036,get4 s37036 0) p37036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h70 h74 h78 h90 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s37036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z7442,(R u1 Z4 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4887 u78 78) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1833 4),Z5837,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R Z6773 u70 70),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7677 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),Z5157,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2032,(R Z6142 u74 74),Z2032,Z2032⟩,⟨(R u121 Z2935 121),Z6904,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4440 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u96 96),(R (R Z5474 u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2271 106),(R Z6400 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3180 u64 64),(R Z7076 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z658,(R (R (R Z4738 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1565,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1565,Z1565⟩,⟨(R u47 Z2459 47),Z6622,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3446,Z7220,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z7468,(R u65 Z23 65)⟩,⟨(R u90 Z892 90),(R (R Z4966 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 Z1874 53),(R Z5978 u70 70),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6797 u70 70),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z248,(R Z4094 u112 112),Z7749,Z248⟩,⟨Z1100,Z5224,Z1100,Z1100⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6214,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z526,(R (R Z4467 u32 32) u96 96),Z526,Z526⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R Z5509 u32 32) u96 96),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨Z2339,Z6450,Z2339,Z2339⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z7106 u64 64) u74 74),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z705,(R (R (R Z4771 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5645 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2576,(R Z6686 u64 64),Z2576,Z2576⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,Z7529,(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,Z5004,Z950,Z950⟩,⟨Z1939,(R Z6030 u74 74),Z1939,Z1939⟩,⟨(R u117 Z2788 117),(R Z6840 u70 70),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z317,Z4230,Z7819,Z317⟩,⟨Z1134,Z5263,Z1134,Z1134⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6280,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3052,Z7004,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z566 4),(R Z4596 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z5558,Z1450,Z1450⟩,⟨Z2368,Z6498,Z2368,Z2368⟩,⟨Z3351,(R Z7137 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u47 Z721 47),(R Z4824 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1736 u42 42),Z5722,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,(R Z6727 u70 70),Z2648,Z2648⟩,⟨Z3579,Z7349,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,Z7599,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z5095 u91 91) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1982 47),Z6088,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2905 120),(R Z6870 u70 70),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4371 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1178 u119 119),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2235,Z6332,Z2235,Z2235⟩,⟨(R Z3099 u122 122),(R Z7053 u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z639,(R Z4652 u112 112),Z639,Z639⟩,⟨Z1496,(R (R Z5597 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u47 Z2412 47),Z6561,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3388,Z7178,Z3388,Z3388⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4852 u78 78) u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1799,Z5794,Z1799,Z1799⟩,⟨(R u120 Z2693 120),(R (R (R Z6747 u64 64) u70 70) u74 74),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3641,Z7411,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7447,(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4892 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5851 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6780 u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4018 u78 78),(R Z7687 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),Z5171,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2054 u56 56),(R Z6156 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2939 121),Z6913,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4446 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5483 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2282 106),Z6412,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3198,(R (R Z7081 u64 64) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z662,(R (R Z4744 u78 78) u112 112),Z662,Z662⟩,⟨Z1569,(R (R Z5630 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2472,Z6634,Z2472,Z2472⟩,⟨Z3471,(R Z7237 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7474,(R u65 Z28 65)⟩,⟨(R u90 Z899 90),Z4976,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1900 117),(R Z5990 u70 70),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R Z6809 u70 70),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z253,(R (R Z4138 u32 32) u96 96),Z7759,Z253⟩,⟨Z1107,(R (R Z5236 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u121 Z2121 121),Z6234,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z6961,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4518,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2346,Z6460,Z2346,Z2346⟩,⟨(R u120 Z3301 120),(R Z7113 u74 74),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4802 u78 78) u91 91),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1659,(R (R Z5652 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2598,(R Z6700 u64 64),Z2598,Z2598⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7573,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z5022 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1951,Z6046,Z1951,Z1951⟩,⟨(R u53 Z2819 53),(R Z6846 u70 70),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z327,(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7839 u64 64),Z327⟩,⟨Z1146,Z5291,Z1146,Z1146⟩,⟨(R u47 Z2194 47),Z6298,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4612,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1472,Z5565,Z1472,Z1472⟩,⟨(R u106 Z2391 106),Z6518,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,(R Z7143 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u106 Z1749 106),Z5729,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2662 u119 119),(R (R Z6734 u70 70) u74 74),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3589,Z7364,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,Z7625,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1995 47),(R Z6102 u74 74),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R (R Z6880 u64 64) u70 70),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4386,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2239,(R Z6346 u64 64),Z2239,Z2239⟩,⟨(R Z3104 u122 122),(R Z7059 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z645,(R Z4668 u112 112),Z645,Z645⟩,⟨Z1500,(R (R Z5602 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u47 Z2416 47),(R Z6568 u64 64),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3415,(R Z7187 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z4857 u78 78),Z758,Z758⟩,⟨Z1808,(R Z5800 u112 112),Z1808,Z1808⟩,⟨(R u120 Z2698 120),(R Z6752 u70 70),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3647,Z7418,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R Z7452 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4903 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),Z5914,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z6784 u70 70),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),Z7701,(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5211 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨(R u121 Z2943 121),Z6923,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4451 u32 32) u96 96),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1315 90),(R (R Z5492 u91 91) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u47 Z2299 47),Z6422,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3209 u122 122),(R Z7095 u74 74),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z666,(R Z4749 u78 78),Z666,Z666⟩,⟨Z1573,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6652 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7479,(R u65 Z32 65)⟩,⟨Z913,(R (R Z4983 u32 32) u96 96),Z913,Z913⟩,⟨(R u117 Z1909 117),(R Z6002 u70 70),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6822 u70 70),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z302,Z4166,Z7776,Z302⟩,⟨Z1120,(R (R Z5241 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u121 Z2128 121),Z6260,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z6972,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4528 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R (R Z5519 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2351,Z6474,Z2351,Z2351⟩,⟨Z3321,(R Z7124 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z713,(R (R Z4808 u78 78) u91 91),Z713,Z713⟩,⟨(R u65 Z1698 65),(R Z5680 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R Z6714 u70 70),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3545,Z7302,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,Z7582,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z5033,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z6061,Z1962,Z1962⟩,⟨(R u120 Z2896 120),(R Z6851 u70 70),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z332,(R Z4338 u91 91),Z332,Z332⟩,⟨Z1157,(R Z5297 u112 112),Z1157,Z1157⟩,⟨(R u47 Z2207 47),Z6310,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3085,(R Z7039 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z599,(R Z4622 u112 112),Z599,Z599⟩,⟨Z1478,Z5575,Z1478,Z1478⟩,⟨(R u47 Z2404 47),Z6533,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3375,(R Z7154 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z736,(R (R (R Z4835 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1765,(R Z5736 u112 112),Z1765,Z1765⟩,⟨Z2669,(R (R Z6738 u70 70) u74 74),Z2669,Z2669⟩,⟨Z3595,Z7384,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R Z7651 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,(R Z6118 u74 74),Z2016,Z2016⟩,⟨(R u57 Z2917 57),(R Z6890 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1205 u56 56),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7067 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4690,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1520,(R (R Z5607 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u47 Z2420 47),Z6588,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3422,Z7191,Z3422,Z3422⟩⟩,⟨⟨(R Z779 u32 32),(R Z4873 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1816,Z5806,Z1816,Z1816⟩,⟨(R u120 Z2703 120),(R Z6757 u70 70),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3677,Z7425,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7456,(R u1 Z18 1)⟩,⟨(R Z885 u26 26),Z4928,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1862 68),(R Z5962 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),(R Z6789 u70 70),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4071 u32 32) u96 96),Z7737,(R u65 Z218 65)⟩,⟨Z1088,(R Z5216 u91 91),Z1088,Z1088⟩,⟨(R u120 Z2072 120),Z6200,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2948 57),Z6935,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z515,(R (R Z4462 u32 32) u96 96),Z515,Z515⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5498 u91 91),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2320,Z6434,Z2320,Z2320⟩,⟨Z3244,(R Z7099 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z670,(R (R Z4761 u78 78) u112 112),Z670,Z670⟩,⟨Z1595,(R (R Z5640 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6666,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,Z7259,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R Z7488 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4988 u32 32) u96 96),Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z6016 u70 70),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2784 117),(R (R Z6828 u64 64) u70 70),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z307,Z4198,(R Z7786 u64 64),Z307⟩,⟨(R Z1126 u70 70),(R (R Z5246 u32 32) u96 96),(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u106 Z2173 106),Z6272,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3036 121),Z6992,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4546,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1435 90),(R Z5535 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2358,(R Z6490 u64 64),Z2358,Z2358⟩,⟨Z3331,(R Z7132 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z717,(R Z4814 u78 78),Z717,Z717⟩,⟨Z1712,(R Z5691 u112 112),Z1712,Z1712⟩,⟨Z2634,(R Z6720 u70 70),Z2634,Z2634⟩,⟨Z3550,Z7328,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,Z7588,(R u4 Z145 4)⟩,⟨(R u4 Z982 4),(R Z5066 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1973 u70 70),Z6074,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u120 Z2901 120),(R Z6863 u70 70),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4350 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,(R (R Z5424 u91 91) u112 112),Z1163,Z1163⟩,⟨Z2223,Z6322,Z2223,Z2223⟩,⟨Z3095,(R Z7043 u74 74),Z3095,Z3095⟩⟩,⟨⟨Z615,Z4632,Z615,Z615⟩,⟨Z1485,(R (R Z5592 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u47 Z2408 47),Z6544,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3382,(R Z7165 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z743,(R Z4843 u78 78),Z743,Z743⟩,⟨Z1789,(R Z5789 u112 112),Z1789,Z1789⟩,⟨Z2681,(R (R Z6742 u70 70) u74 74),Z2681,Z2681⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R Z7659 u64 64),(R u68 Z166 68)⟩,⟨Z1023,(R (R Z5126 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6130 u74 74),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u57 Z2926 57),(R Z6897 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R (R Z4428 u32 32) u96 96),Z387,Z387⟩,⟨(R u120 Z1215 120),(R (R Z5457 u91 91) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2266 u42 42),Z6374,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7071 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z654,Z4708,Z654,Z654⟩,⟨(R u90 Z1544 90),(R (R Z5620 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u47 Z2427 47),Z6602,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3428,Z7197,Z3428,Z3428⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4882 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1825 4),(R Z5822 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2709 120),(R Z6766 u70 70),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3696,(R Z7433 u64 64),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R Z7443 u64 64),(R u1 Z5 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4888 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z5842 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),(R Z6774 u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7680,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R Z5158 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2051 u56 56),(R Z6146 u74 74),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2936 121),Z6907,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5476 u91 91),Z1235,Z1235⟩,⟨(R u106 Z2272 106),Z6402,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3181 u64 64),(R Z7077 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z659,(R Z4740 u78 78),Z659,Z659⟩,⟨Z1566,(R (R Z5626 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u47 Z2461 47),(R Z6626 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3456,Z7221,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,Z7469,(R u65 Z24 65)⟩,⟨Z894,Z4968,Z894,Z894⟩,⟨(R u53 Z1879 53),(R Z5982 u70 70),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,(R Z6806 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z249,Z4122,(R Z7753 u64 64),Z249⟩,⟨Z1101,Z5227,Z1101,Z1101⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6218,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),Z6942,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z532,(R (R Z4468 u32 32) u96 96),Z532,Z532⟩,⟨Z1346,(R (R Z5510 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2342 u111 111),Z6453,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3291,(R Z7107 u74 74),Z3291,Z3291⟩⟩,⟨⟨Z706,(R Z4773 u78 78),Z706,Z706⟩,⟨(R Z1603 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2581,(R Z6688 u64 64),Z2581,Z2581⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7530 u64 64),Z88⟩,⟨Z956,(R Z5005 u112 112),Z956,Z956⟩,⟨Z1942,Z6034,Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z6842 u70 70),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z321,Z4236,(R Z7822 u64 64),Z321⟩,⟨Z1135,Z5267,Z1135,Z1135⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6286,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3072,Z7005,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R Z5559 u112 112),Z1469,Z1469⟩,⟨(R u106 Z2379 106),Z6500,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3352,(R Z7139 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z722,(R (R (R Z4826 u32 32) u78 78) u96 96),Z722,Z722⟩,⟨(R u106 Z1740 106),Z5723,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2649,(R (R Z6731 u70 70) u74 74),Z2649,Z2649⟩,⟨Z3583,Z7353,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,Z7600,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R (R Z5102 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6874 u70 70),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4372 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1179 u119 119),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R Z2236 u111 111),Z6334,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3100 u122 122),(R Z7055 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z640,(R Z4654 u112 112),Z640,Z640⟩,⟨Z1497,(R (R Z5599 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u47 Z2413 47),Z6562,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3390,Z7179,Z3390,Z3390⟩⟩,⟨⟨(R Z755 u111 111),(R Z4853 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1802,Z5795,Z1802,Z1802⟩,⟨Z2694,(R Z6749 u70 70),Z2694,Z2694⟩,⟨Z3642,Z7412,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3737,Z7448,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z4893 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5852 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6781 u70 70),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z175,(R (R Z4023 u78 78) u112 112),(R Z7696 u64 64),Z175⟩,⟨(R u117 Z1064 117),(R Z5176 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2055 u56 56),(R Z6162 u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2940 121),(R Z6916 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4447 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5487 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u106 Z2284 106),Z6414,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3200,(R Z7084 u74 74),Z3200,Z3200⟩⟩,⟨⟨Z663,(R Z4745 u78 78),Z663,Z663⟩,⟨Z1570,(R (R Z5631 u32 32) u96 96),Z1570,Z1570⟩,⟨(R Z2480 u64 64),Z6638,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,Z7242,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7475,(R u65 Z29 65)⟩,⟨(R u90 Z901 90),(R (R Z4979 u32 32) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1903 117),(R Z5994 u70 70),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R Z6814 u70 70),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z254,(R (R Z4140 u32 32) u96 96),(R Z7762 u64 64),Z254⟩,⟨Z1113,(R (R Z5238 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u121 Z2123 121),Z6236,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),Z6964,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4520,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1363,(R (R Z5515 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2347 u111 111),Z6462,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7114 u74 74),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z710,(R (R Z4804 u78 78) u91 91),Z710,Z710⟩,⟨(R u1 Z1663 1),(R Z5656 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6710 u64 64),Z2602,Z2602⟩,⟨Z3538,Z7297,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,Z7574,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),Z5024,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1952,Z6050,Z1952,Z1952⟩,⟨(R u53 Z2820 53),(R (R Z6847 u64 64) u70 70),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z328,(R Z4326 u91 91),(R Z7845 u64 64),Z328⟩,⟨Z1151,(R Z5292 u112 112),Z1151,Z1151⟩,⟨(R u47 Z2196 47),Z6302,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3077 u64 64),Z7023,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4614,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R Z5566 u112 112),Z1473,Z1473⟩,⟨(R (R Z2398 u78 78) u112 112),Z6526,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3359,(R (R Z7144 u64 64) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z732,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z732,Z732⟩,⟨(R u106 Z1752 106),Z5730,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2665 u119 119),(R (R Z6735 u70 70) u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3591,Z7365,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,Z7641,(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,(R Z6106 u74 74),Z2004,Z2004⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z6884 u74 74),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4390,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1183,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1183,Z1183⟩,⟨(R Z2240 u111 111),(R Z6348 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3105,(R Z7062 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z646 u78 78),(R Z4669 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1508,(R (R Z5603 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u47 Z2417 47),Z6570,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3417,Z7188,Z3417,Z3417⟩⟩,⟨⟨Z762,(R Z4858 u78 78),Z762,Z762⟩,⟨Z1813,(R Z5801 u112 112),Z1813,Z1813⟩,⟨(R u120 Z2699 120),(R Z6753 u70 70),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3649,(R Z7422 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,Z7453,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z4908 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5950 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z6786 u70 70),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4039 u78 78),(R Z7704 u64 64),(R u65 Z212 65)⟩,⟨Z1070,(R Z5213 u91 91),Z1070,Z1070⟩,⟨(R u120 Z2062 120),Z6182,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2944 121),Z6928,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,(R (R Z4452 u32 32) u96 96),Z493,Z493⟩,⟨(R u90 Z1316 90),(R (R Z5493 u91 91) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u47 Z2306 47),Z6426,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3211,(R Z7096 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z667,(R Z4750 u78 78),Z667,Z667⟩,⟨Z1579,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1579,Z1579⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6654,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,Z7250,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,Z7481,(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z4984 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u117 Z1911 117),(R Z6006 u70 70),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6823 u70 70),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z303,Z4186,Z7777,Z303⟩,⟨(R Z1123 u70 70),(R (R Z5242 u32 32) u96 96),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u106 Z2163 106),Z6262,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3026 121),Z6977,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4532,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,(R (R Z5520 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2352,Z6480,Z2352,Z2352⟩,⟨Z3323,(R Z7128 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4811 u78 78) u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),(R Z6716 u70 70),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3546,Z7303,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,Z7584,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z5035,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,Z6066,Z1964,Z1964⟩,⟨(R u120 Z2897 120),(R Z6852 u70 70),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z333,(R Z4340 u91 91),Z333,Z333⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨(R u47 Z2208 47),Z6314,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3086,(R Z7040 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z602,Z4626,Z602,Z602⟩,⟨Z1479,(R (R Z5589 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u47 Z2405 47),Z6537,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3376,(R Z7158 u74 74),Z3376,Z3376⟩⟩,⟨⟨Z737,(R (R (R Z4836 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨Z1782,(R Z5737 u112 112),Z1782,Z1782⟩,⟨Z2670,(R (R Z6739 u70 70) u74 74),Z2670,Z2670⟩,⟨Z3596,Z7388,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,Z7654,(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6122 u74 74),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u57 Z2918 57),(R Z6891 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4422 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5447 u91 91) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2248,Z6361,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7068 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4692,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u90 Z1531 90),(R (R Z5617 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2421 47),Z6594,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3424,Z7192,Z3424,Z3424⟩⟩,⟨⟨Z780,(R Z4874 u78 78),Z780,Z780⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨(R u120 Z2704 120),(R Z6759 u70 70),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3689,Z7428,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7457,(R u65 Z20 65)⟩,⟨Z887,(R (R (R Z4953 u32 32) u91 91) u96 96),Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z5966 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),(R Z6791 u70 70),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4072 u32 32) u96 96),Z7739,(R u65 Z219 65)⟩,⟨Z1090,(R Z5220 u91 91),Z1090,Z1090⟩,⟨(R Z2078 u112 112),Z6202,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2951 57),Z6936,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,(R (R Z4464 u32 32) u96 96),Z517,Z517⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R Z5502 u91 91),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨Z2326,Z6442,Z2326,Z2326⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7101 u74 74),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z671,(R Z4763 u78 78),Z671,Z671⟩,⟨Z1599,(R (R Z5641 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,Z7260,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,Z7490,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z4989 u32 32) u96 96),Z941,Z941⟩,⟨Z1919,(R Z6022 u70 70),Z1919,Z1919⟩,⟨(R u117 Z2785 117),(R Z6829 u70 70),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z310,(R (R Z4202 u32 32) u96 96),Z7787,Z310⟩,⟨(R Z1127 u70 70),Z5259,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6274,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3037 121),(R Z7000 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1436 90),Z5541,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2362,(R Z6491 u64 64),Z2362,Z2362⟩,⟨Z3337,(R Z7133 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u47 Z718 47),(R Z4815 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1724,(R Z5692 u112 112),Z1724,Z1724⟩,⟨Z2635,(R Z6722 u70 70),Z2635,Z2635⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3862,Z7593,(R u4 Z149 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1974 u70 70),Z6078,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u120 Z2902 120),(R Z6864 u70 70),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4368 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,(R Z5426 u91 91),Z1169,Z1169⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,⟨Z3096,(R Z7046 u74 74),Z3096,Z3096⟩⟩,⟨⟨Z621,Z4638,Z621,Z621⟩,⟨Z1487,(R (R Z5593 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u47 Z2409 47),Z6545,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3384,(R (R Z7166 u64 64) u74 74),Z3384,Z3384⟩⟩,⟨⟨Z745,(R Z4848 u78 78),Z745,Z745⟩,⟨Z1790,Z5790,Z1790,Z1790⟩,⟨(R Z2689 u56 56),(R (R Z6743 u70 70) u74 74),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3632,Z7399,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3992 u78 78) u91 91),(R Z7666 u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),Z5130,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6134 u74 74),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 Z2927 57),(R (R Z6900 u64 64) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4434 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1218 120),(R Z5462 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2267,Z6382,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7072 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z655,Z4732,Z655,Z655⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5622 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2455 47),Z6606,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4883 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1827 4),Z5826,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2710 120),(R Z6768 u70 70),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3725,Z7434,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7444,(R u1 Z7 1)⟩,⟨Z811,(R Z4889 u78 78),Z811,Z811⟩,⟨(R u4 Z1836 4),(R Z5845 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z6775 u70 70),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4008 u78 78),(R Z7681 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),Z5164,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2052,(R Z6150 u74 74),Z2052,Z2052⟩,⟨(R u121 Z2937 121),Z6908,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5481 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,Z6406,Z2276,Z2276⟩,⟨(R Z3182 u64 64),(R Z7078 u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z660,(R Z4742 u78 78),Z660,Z660⟩,⟨Z1567,(R (R Z5627 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u47 Z2463 47),(R Z6628 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3469,Z7223,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z7470,(R u65 Z25 65)⟩,⟨(R u90 Z895 90),Z4971,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1881 53),(R Z5986 u70 70),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2758 53),(R Z6807 u70 70),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z250,(R Z4130 u91 91),Z7754,Z250⟩,⟨Z1103,(R Z5228 u112 112),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6226,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3003 57),Z6944,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4488 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1347,(R (R Z5512 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2344 u111 111),Z6454,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u120 Z3292 120),(R Z7108 u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z707,(R Z4781 u78 78),Z707,Z707⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2582,Z6694,Z2582,Z2582⟩,⟨Z3527,(R Z7277 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,Z7567,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),Z5011,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1945,Z6038,Z1945,Z1945⟩,⟨(R u53 Z2817 53),(R Z6843 u70 70),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z322,(R Z4314 u91 91),Z7833,Z322⟩,⟨Z1136,Z5277,Z1136,Z1136⟩,⟨Z2189,(R Z6292 u64 64),Z2189,Z2189⟩,⟨(R Z3073 u64 64),(R Z7008 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4602,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z5563,Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z6502,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3353,(R Z7140 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u106 Z1743 106),Z5724,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2660 u119 119),(R (R Z6732 u70 70) u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3585,Z7358,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,Z7601,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z5108 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1986 47),(R Z6098 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z6876 u70 70),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4378,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1180 u119 119),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R Z2237 u111 111),Z6336,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3101 u122 122),(R Z7057 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z641,(R Z4656 u112 112),Z641,Z641⟩,⟨Z1498,(R (R Z5600 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u47 Z2414 47),Z6564,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3412,Z7181,Z3412,Z3412⟩⟩,⟨⟨(R Z756 u111 111),(R Z4854 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1803,(R Z5796 u112 112),Z1803,Z1803⟩,⟨Z2696,(R Z6750 u70 70),Z2696,Z2696⟩,⟨Z3644,Z7413,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,Z7449,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z4895 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5862,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z6782 u70 70),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4027 u78 78),Z7699,(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R Z5177 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2056 u56 56),(R (R Z6166 u64 64) u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2941 121),Z6917,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4448 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1279 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2293 u112 112),Z6416,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3205 u122 122),(R Z7085 u74 74),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z664,(R Z4746 u78 78),Z664,Z664⟩,⟨Z1571,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6646,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7477,(R u65 Z30 65)⟩,⟨(R u90 Z905 90),(R (R Z4980 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1905 117),(R Z5996 u70 70),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),(R Z6819 u70 70),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z4158,(R Z7765 u64 64),Z281⟩,⟨Z1115,(R (R Z5239 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z6242,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z6967,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4522,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1364,(R (R Z5516 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2348,Z6466,Z2348,Z2348⟩,⟨Z3317,(R (R Z7117 u64 64) u74 74),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4805 u78 78) u91 91),Z711,Z711⟩,⟨(R u65 Z1689 65),Z5672,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6712 u64 64),Z2605,Z2605⟩,⟨Z3540,Z7298,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),Z5028,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1955,Z6054,Z1955,Z1955⟩,⟨(R u53 Z2821 53),(R Z6848 u70 70),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z329,(R Z4328 u91 91),Z329,Z329⟩,⟨Z1155,(R Z5293 u112 112),Z1155,Z1155⟩,⟨Z2198,Z6306,Z2198,Z2198⟩,⟨Z3083,(R Z7026 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z592 68),Z4616,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,(R Z5570 u112 112),Z1475,Z1475⟩,⟨(R u47 Z2402 47),(R Z6530 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3372,(R (R Z7151 u64 64) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z733,(R (R (R Z4832 u32 32) u78 78) u96 96),Z733,Z733⟩,⟨(R u106 Z1755 106),Z5731,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2666,(R (R Z6736 u70 70) u74 74),Z2666,Z2666⟩,⟨Z3593,Z7366,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R Z7642 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,(R Z6110 u74 74),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R Z6886 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4394 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1185,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1185,Z1185⟩,⟨(R Z2241 u111 111),Z6350,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7063 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4672 u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1509,(R (R Z5605 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u47 Z2418 47),Z6578,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3418,Z7189,Z3418,Z3418⟩⟩,⟨⟨Z765,(R Z4868 u78 78),Z765,Z765⟩,⟨Z1814,Z5802,Z1814,Z1814⟩,⟨Z2700,(R Z6754 u70 70),Z2700,Z2700⟩,⟨Z3651,Z7423,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,Z7454,(R u1 Z15 1)⟩,⟨Z859,(R (R Z4924 u32 32) u96 96),Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5954 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z6787 u70 70),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4040 u78 78),Z7734,(R u65 Z213 65)⟩,⟨Z1076,(R Z5214 u91 91),Z1076,Z1076⟩,⟨(R u120 Z2066 120),Z6190,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6933,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z512,(R (R Z4458 u32 32) u96 96),Z512,Z512⟩,⟨(R u90 Z1319 90),(R Z5494 u91 91),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u47 Z2308 47),Z6428,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u47 Z3231 47),(R Z7097 u74 74),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z668,(R (R Z4753 u78 78) u91 91),Z668,Z668⟩,⟨Z1593,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6656,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7252,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R Z7482 u64 64),(R u65 Z34 65)⟩,⟨Z935,(R (R Z4985 u32 32) u96 96),Z935,Z935⟩,⟨(R u117 Z1913 117),(R Z6010 u70 70),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6824 u70 70),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z304,(R Z4194 u91 91),Z7782,Z304⟩,⟨Z1124,(R (R Z5244 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u106 Z2164 106),Z6266,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3027 121),Z6978,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4542,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5525 u112 112),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2356,Z6486,Z2356,Z2356⟩,⟨Z3325,(R Z7129 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4812 u78 78) u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u65 Z1703 65),Z5686,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6718 u70 70),Z2613,Z2613⟩,⟨Z3547,(R Z7306 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3859,Z7586,(R u4 Z143 4)⟩,⟨(R u4 Z978 4),(R Z5041 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1967,Z6068,Z1967,Z1967⟩,⟨(R u120 Z2899 120),(R Z6854 u70 70),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z334,(R (R Z4342 u91 91) u112 112),Z334,Z334⟩,⟨Z1160,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1160,Z1160⟩,⟨Z2217,Z6316,Z2217,Z2217⟩,⟨Z3087,(R Z7041 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨Z1481,(R (R Z5590 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u47 Z2406 47),Z6538,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3378,(R Z7159 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z739,(R (R (R Z4837 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1787,Z5751,Z1787,Z1787⟩,⟨Z2674,(R (R Z6740 u70 70) u74 74),Z2674,Z2674⟩,⟨Z3609,(R Z7391 u64 64),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,Z7655,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2026 u119 119),(R Z6126 u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z2920 57),(R Z6892 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4424 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5455 u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2259,Z6362,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7069 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z651,Z4702,Z651,Z651⟩,⟨(R u90 Z1533 90),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u47 Z2423 47),(R Z6598 u64 64),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3425,Z7193,Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),(R Z4875 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1818,(R Z5817 u112 112),Z1818,Z1818⟩,⟨(R u120 Z2705 120),(R Z6760 u70 70),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3691,Z7429,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7459,(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z4957 u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1864 68),(R Z5970 u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R (R Z6792 u64 64) u70 70),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z225 u70 70),Z4080,(R Z7740 u64 64),(R Z225 u70 70)⟩,⟨Z1093,(R Z5221 u91 91),Z1093,Z1093⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨Z2999,Z6937,Z2999,Z2999⟩⟩,⟨⟨Z518,(R (R Z4465 u32 32) u96 96),Z518,Z518⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5506 u91 91),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2328,(R Z6446 u64 64),Z2328,Z2328⟩,⟨(R Z3259 u119 119),(R Z7103 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z672,(R Z4765 u78 78),Z672,Z672⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2560,(R Z6672 u64 64),Z2560,Z2560⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,Z7492,(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R (R Z4990 u32 32) u96 96),Z944,Z944⟩,⟨Z1924,(R (R Z6026 u64 64) u70 70),Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z6835 u70 70),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z315,(R (R Z4204 u32 32) u96 96),(R Z7790 u64 64),Z315⟩,⟨(R Z1128 u70 70),Z5260,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6276,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3039 121),Z7002,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4590,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5551,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2363,(R Z6492 u64 64),Z2363,Z2363⟩,⟨Z3339,(R Z7135 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z719,(R Z4818 u78 78),Z719,Z719⟩,⟨(R Z1734 u42 42),Z5717,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,(R Z6725 u70 70),Z2639,Z2639⟩,⟨Z3575,Z7339,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R Z7596 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z5090 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1975 u70 70),Z6080,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u120 Z2903 120),(R Z6865 u70 70),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4369 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,(R Z5428 u91 91),Z1172,Z1172⟩,⟨Z2225,Z6328,Z2225,Z2225⟩,⟨Z3097,(R Z7048 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z637,Z4644,Z637,Z637⟩,⟨Z1490,(R (R Z5595 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u47 Z2410 47),Z6549,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3385,(R (R Z7169 u64 64) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z748,(R Z4850 u78 78),Z748,Z748⟩,⟨Z1791,Z5791,Z1791,Z1791⟩,⟨Z2690,(R (R Z6744 u70 70) u74 74),Z2690,Z2690⟩,⟨Z3633,Z7401,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3994 u78 78),(R Z7672 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z5131 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R Z6136 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4436 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1221 120),(R Z5463 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2268 u42 42),Z6394,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3158,(R Z7073 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z656,(R Z4733 u78 78),Z656,Z656⟩,⟨Z1553,(R (R Z5623 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u47 Z2456 47),Z6610,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3441,(R Z7201 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4884 u78 78) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1828 4),Z5827,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R Z6769 u70 70),Z2716,Z2716⟩,⟨Z3726,Z7435,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7445,(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R Z4891 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5846 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R (R Z6778 u64 64) u70 70),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4016 u78 78),(R Z7684 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R Z5165 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2053 u56 56),(R Z6154 u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5482 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2278,Z6409,Z2278,Z2278⟩,⟨Z3183,(R Z7080 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z661,(R Z4743 u78 78),Z661,Z661⟩,⟨Z1568,(R (R Z5629 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2465,Z6630,Z2465,Z2465⟩,⟨Z3470,(R Z7226 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z7472,(R u65 Z26 65)⟩,⟨Z897,(R Z4972 u112 112),Z897,Z897⟩,⟨(R u53 Z1885 53),(R Z5989 u70 70),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6808 u70 70),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,Z4134,(R Z7758 u64 64),Z251⟩,⟨Z1104,(R (R Z5235 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6232 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨Z1349,(R (R Z5513 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2345 u111 111),Z6458,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u120 Z3295 120),(R Z7109 u74 74),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z708,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z708,Z708⟩,⟨(R Z1605 u91 91),(R (R Z5651 u32 32) u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2585,Z6696,Z2585,Z2585⟩,⟨Z3531,(R Z7289 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,Z7568,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,Z5021,Z966,Z966⟩,⟨Z1948,Z6042,Z1948,Z1948⟩,⟨(R u53 Z2818 53),(R Z6844 u70 70),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z323,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7836 u64 64),Z323⟩,⟨Z1137,(R Z5285 u112 112),Z1137,Z1137⟩,⟨Z2191,Z6294,Z2191,Z2191⟩,⟨(R Z3074 u64 64),Z7018,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5564,Z1471,Z1471⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3355,(R Z7141 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z724 47),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u106 Z1746 106),(R Z5725 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2661 u119 119),(R (R Z6733 u70 70) u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3586,(R Z7361 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R Z7604 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1990,(R Z6100 u64 64),Z1990,Z1990⟩,⟨(R u120 (R Z2908 u119 119) 120),(R (R Z6877 u64 64) u70 70),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4380,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1181 u119 119),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R Z2238 u111 111),Z6342,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3102 u122 122),(R Z7058 u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z644,(R Z4666 u112 112),Z644,Z644⟩,⟨Z1499,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1499,Z1499⟩,⟨(R u47 Z2415 47),(R Z6565 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3413,Z7184,Z3413,Z3413⟩⟩,⟨⟨(R Z757 u111 111),(R Z4856 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1805,(R Z5797 u112 112),Z1805,Z1805⟩,⟨(R u120 Z2697 120),(R Z6751 u70 70),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3645,Z7414,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7451,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4902 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z5903,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6783 u70 70),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4031 u78 78),Z7700,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2059 120),(R (R Z6168 u64 64) u74 74),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2942 121),Z6919,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4450 u32 32) u96 96),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z5489 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨(R Z3206 u122 122),(R Z7086 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z665,(R Z4748 u78 78),Z665,Z665⟩,⟨Z1572,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6650 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7247 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R Z7478 u64 64),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),(R (R Z4982 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1907 117),(R Z5998 u70 70),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z6820 u70 70),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z289,(R Z4162 u112 112),(R Z7768 u64 64),Z289⟩,⟨Z1117,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1117,Z1117⟩,⟨(R u121 Z2126 121),Z6253,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4526 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R (R Z5518 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2350,Z6470,Z2350,Z2350⟩,⟨Z3319,(R Z7118 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u47 Z712 47),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u65 Z1692 65),(R Z5673 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R (R Z6713 u70 70) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3543,Z7301,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R Z7577 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z5029 u112 112),Z970,Z970⟩,⟨Z1961,Z6058,Z1961,Z1961⟩,⟨(R u53 Z2822 53),(R Z6850 u70 70),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,(R Z4334 u91 91),Z330,Z330⟩,⟨Z1156,(R Z5296 u112 112),Z1156,Z1156⟩,⟨(R u47 Z2202 47),Z6309,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3084,(R Z7038 u74 74),Z3084,Z3084⟩⟩,⟨⟨(R Z595 u74 74),Z4620,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1476,(R Z5571 u112 112),Z1476,Z1476⟩,⟨(R u47 Z2403 47),(R Z6532 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3373,(R Z7153 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z734,(R (R (R Z4833 u32 32) u78 78) u96 96),Z734,Z734⟩,⟨Z1761,(R Z5732 u112 112),Z1761,Z1761⟩,⟨Z2668,(R (R Z6737 u70 70) u74 74),Z2668,Z2668⟩,⟨Z3594,(R Z7369 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,Z7643,(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,(R Z6114 u74 74),Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R Z6888 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4396 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7064 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4674,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1510,(R (R Z5606 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u47 Z2419 47),Z6580,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3420,Z7190,Z3420,Z3420⟩⟩,⟨⟨Z773,(R (R Z4869 u78 78) u112 112),Z773,Z773⟩,⟨Z1815,Z5805,Z1815,Z1815⟩,⟨Z2701,(R Z6755 u70 70),Z2701,Z2701⟩,⟨Z3675,Z7424,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,Z7455,(R u1 Z17 1)⟩,⟨Z864,Z4926,Z864,Z864⟩,⟨(R u68 Z1860 68),(R (R Z5958 u70 70) u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R Z6788 u70 70),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4070 u32 32) u96 96),Z7736,(R u65 Z214 65)⟩,⟨Z1087,(R (R Z5215 u91 91) u112 112),Z1087,Z1087⟩,⟨(R u120 Z2068 120),Z6193,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,(R (R Z4460 u32 32) u96 96),Z514,Z514⟩,⟨(R u90 Z1325 90),(R Z5497 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2313,Z6430,Z2313,Z2313⟩,⟨(R Z3233 u64 64),(R Z7098 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z669,(R (R (R Z4755 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1594,(R (R Z5638 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6660,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3496,(R Z7256 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3797,(R Z7485 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z4986 u32 32) u96 96),Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z6014 u70 70),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6825 u70 70),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z306,(R Z4196 u91 91),Z7783,Z306⟩,⟨(R Z1125 u70 70),(R (R Z5245 u32 32) u96 96),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R u106 Z2167 106),Z6270,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3028 121),(R Z6981 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4544,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5534,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2357,(R Z6489 u64 64),Z2357,Z2357⟩,⟨Z3327,(R Z7131 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z716,(R (R (R Z4813 u32 32) u78 78) u96 96),Z716,Z716⟩,⟨Z1706,(R Z5687 u112 112),Z1706,Z1706⟩,⟨Z2623,(R Z6719 u70 70),Z2623,Z2623⟩,⟨Z3548,Z7323,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,(R Z7587 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R (R Z5060 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨(R u120 Z2900 120),(R (R Z6855 u64 64) u70 70),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4344 u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R Z5423 u91 91),Z1161,Z1161⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,⟨Z3088,(R Z7042 u74 74),Z3088,Z3088⟩⟩,⟨⟨Z609,Z4630,Z609,Z609⟩,⟨Z1484,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1484,Z1484⟩,⟨(R u47 Z2407 47),Z6541,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3380,(R Z7163 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z742,(R (R Z4842 u78 78) u112 112),Z742,Z742⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨Z2675,(R (R Z6741 u70 70) u74 74),Z2675,Z2675⟩,⟨Z3613,(R Z7394 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,Z7656,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6129 u74 74),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 Z2922 57),(R Z6896 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z384 u70 70),(R (R Z4426 u32 32) u96 96),(R Z384 u70 70),(R Z384 u70 70)⟩,⟨(R u120 Z1212 120),(R Z5456 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2264 u42 42),Z6370,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7070 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1535,(R (R Z5619 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u47 Z2426 47),(R Z6600 u64 64),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3427,Z7195,Z3427,Z3427⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4876 u78 78) u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1822 4),(R Z5821 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,(R Z6764 u70 70),Z2706,Z2706⟩,⟨Z3692,Z7432,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7460 u64 64),(R u65 Z22 65)⟩,⟨(R Z890 u26 26),(R (R Z4959 u91 91) u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1871,(R Z5974 u70 70),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6795 u70 70),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z243,Z4086,(R Z7747 u64 64),Z243⟩,⟨Z1098,(R (R Z5222 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z520,(R (R Z4466 u32 32) u96 96),Z520,Z520⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z5507 u91 91),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨Z2330,(R Z6448 u64 64),Z2330,Z2330⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7105 u74 74),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z676,(R Z4766 u78 78),Z676,Z676⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2574,Z6682,Z2574,Z2574⟩,⟨Z3503,(R Z7264 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R Z7511 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,Z5003,Z947,Z947⟩,⟨Z1937,(R (R Z6028 u64 64) u70 70),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z6839 u70 70),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z316,Z4220,(R Z7793 u64 64),Z316⟩,⟨Z1129,(R Z5261 u112 112),Z1129,Z1129⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6278,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3050 u91 91),Z7003,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4594 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5552 u112 112),Z1447,Z1447⟩,⟨Z2364,Z6493,Z2364,Z2364⟩,⟨Z3341,(R (R Z7136 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4819 u78 78) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1735,(R Z5718 u112 112),Z1735,Z1735⟩,⟨Z2647,(R Z6726 u70 70),Z2647,Z2647⟩,⟨Z3577,(R Z7342 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,Z7597,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z5094 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z6086,Z1977,Z1977⟩,⟨(R u120 Z2904 120),(R Z6869 u70 70),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4370 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1177 u119 119),(R Z5430 u91 91),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2230,Z6330,Z2230,Z2230⟩,⟨Z3098,(R Z7049 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z638,(R Z4650 u112 112),Z638,Z638⟩,⟨Z1495,(R (R Z5596 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u47 Z2411 47),Z6553,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3386,Z7173,Z3386,Z3386⟩⟩,⟨⟨(R Z753 u111 111),(R Z4851 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1796,Z5793,Z1796,Z1796⟩,⟨(R Z2692 u56 56),(R (R Z6746 u70 70) u74 74),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3635,Z7402,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3996 u78 78),Z7673,(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),Z5135,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,(R Z6138 u74 74),Z2031,Z2031⟩,⟨(R u57 Z2929 57),Z6902,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4438 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R Z5473 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2270 106),(R Z6398 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),(R Z7075 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z657,(R Z4737 u78 78),Z657,Z657⟩,⟨Z1564,(R (R Z5624 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u47 Z2458 47),Z6614,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3445,Z7218,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4886 u78 78) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1831 4),Z5836,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z6770 u70 70),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3727,Z7439,Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37036 ok37036)
