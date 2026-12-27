import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s16182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963864884700430380) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 8560262142076933308496) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 122609976598687) (lf 3391845)) (node (node (lf 2885787659) (lf 1022439170599796748) (lf 2885787659) (lf 2885787659)) (lf 140200551866527) (lf 1941733) (lf 125353386082332)) (node (node (lf 118208171532435) (lf 127558583976040) (lf 118208171532435) (lf 118208171532435)) (lf 13893198019) (lf 8389599349) (lf 1035953267547095140)) (node (node (lf 2617548835) (lf 8191048001141289992206) (lf 2617548835) (lf 2617548835)) (lf 1098999269854691524) (lf 3211529) (lf 139646432886812))) (node (node (node (lf 1204363) (lf 8053850164) (lf 1204363) (lf 1204363)) (lf 11879702701) (lf 1859779) (lf 3375481)) (node (node (lf 918813498284261508) (lf 124806918995988) (lf 918813498284261508) (lf 918813498284261508)) (lf 15369576645) (lf 7449731119) (lf 1035914784640122910)) (node (node (lf 1269787) (lf 1022431477910601798) (lf 1269787) (lf 1269787)) (lf 8707854109071898132676) (lf 7986798679) (lf 1134993975837704220)) (node (node (lf 1368103) (lf 855768601662275606) (lf 1368103) (lf 1368103)) (lf 122610110881943) (lf 3277079) (lf 113255738097692))) (node (node (node (lf 122887) (lf 1144016568389992506) (lf 122887) (lf 122887)) (lf 11437512780695877238806) (lf 9076870067985174806694) (lf 3473791)) (node (node (lf 1140973581) (lf 1044959918186889238) (lf 1140973581) (lf 1140973581)) (lf 8486466154191170060422) (lf 17248919729) (lf 138547391594548)) (node (node (lf 1946329101) (lf 17181728988) (lf 1946329101) (lf 1946329101)) (lf 122609439662223) (lf 2056379) (lf 918829986595848220)) (node (node (lf 15637749927) (lf 101166882275366) (lf 15637749927) (lf 15637749927)) (lf 66526963769417) (lf 3350935) (lf 138546787336220))) (node (node (node (lf 1384583) (lf 139646433230938) (lf 1384583) (lf 1384583)) (lf 483381) (lf 1941731) (lf 3489890311)) (node (node (lf 5570224147) (lf 1044959919126413348) (lf 5570224147) (lf 5570224147)) (lf 15638012103) (lf 111830139851395718072385586) (lf 117656804655190)) (node (node (lf 122608365592731) (lf 101166882062348) (lf 122608365592731) (lf 122608365592731)) (lf 941365585509941392) (lf 141304358887647) (lf 6442876956)) (node (node (lf 12550791339) (lf 999907981276201030) (lf 12550791339) (lf 12550791339)) (lf 69825498701915) (lf 3424599) (lf 963857187716382750)))) (node (node (node (node (lf 155659) (lf 1026915279752134700) (lf 155659) (lf 155659)) (lf 1360147563759845390) (lf 122609909481630) (lf 3424615)) (node (node (lf 10403029131) (lf 1022399588314824718) (lf 10403029131) (lf 10403029131)) (lf 139650796044446) (lf 16980484325) (lf 9060679708)) (node (node (lf 1253401) (lf 124808529903696) (lf 1253401) (lf 1253401)) (lf 44535388872717) (lf 8389566517) (lf 1144039658604183652)) (node (node (lf 12013854883) (lf 999900281876234254) (lf 12013854883) (lf 12013854883)) (lf 1098999269451923604) (lf 3195149) (lf 102261024309276))) (node (node (node (lf 1597587) (lf 102261024309302) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 107598678076773038304280612) (lf 3473785)) (node (node (lf 43433863667727) (lf 1022439171136667668) (lf 43433863667727) (lf 43433863667727)) (lf 56630687948871) (lf 1958063) (lf 927836090164428844)) (node (node (lf 50031738707979) (lf 1044959921408114758) (lf 50031738707979) (lf 50031738707979)) (lf 1695823) (lf 17114783959) (lf 94561624227868)) (node (node (lf 127005338427555) (lf 999900282413105174) (lf 127005338427555) (lf 127005338427555)) (lf 135804653068487) (lf 3277083) (lf 113257751363612))) (node (node (node (lf 1171591) (lf 963883575995449422) (lf 1171591) (lf 1171591)) (lf 12416516248) (lf 66527500738601) (lf 126452897726469)) (node (node (lf 5435957261) (lf 1022425977399590938) (lf 5435957261) (lf 5435957261)) (lf 5436416071) (lf 17248690353) (lf 963872583764852794)) (node (node (lf 2080595991) (lf 7674485122781442850828) (lf 2080595991) (lf 2080595991)) (lf 8781650092566125265038) (lf 141304224653533) (lf 95663954444316)) (node (node (lf 12416589993) (lf 108864000622662) (lf 12416589993) (lf 12416589993)) (lf 14564384969) (lf 3342661) (lf 8053850140))) (node (node (node (lf 1384581) (lf 1022398488668962828) (lf 1384581) (lf 1384581)) (lf 3959791645) (lf 1958091) (lf 102263641554972)) (node (node (lf 14161191059) (lf 1022431475763118118) (lf 14161191059) (lf 14161191059)) (lf 14564335817) (lf 2007219) (lf 117656670634070)) (node (node (lf 122608365592719) (lf 999900281742016524) (lf 122608365592719) (lf 122608365592719)) (lf 6107586579) (lf 9445881521099734106334) (lf 138546787024924)) (node (node (lf 3020201997) (lf 140751448506448) (lf 3020201997) (lf 3020201997)) (lf 53332690001951) (lf 3277145) (lf 1134993975838195742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102261024309300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015240155279) (lf 6510338137) (lf 3506539)) (node (node (lf 11476787339) (lf 1022431474152505358) (lf 11476787339) (lf 11476787339)) (lf 13624713411) (lf 16980484269) (lf 138547525812252)) (node (node (lf 204821) (lf 122058139721822) (lf 204821) (lf 204821)) (lf 114912724082829) (lf 2007269) (lf 774706000279355420)) (node (node (lf 55528894341157) (lf 828747003763834900) (lf 55528894341157) (lf 55528894341157)) (lf 52232775720983) (lf 3260687) (lf 1135009369000722460))) (node (node (node (lf 172037) (lf 139646433230902) (lf 172037) (lf 172037)) (lf 3691405331) (lf 9003074083391570215076) (lf 3391869)) (node (node (lf 113811198713999) (lf 1022407285433204758) (lf 113811198713999) (lf 113811198713999)) (lf 98531217821735768226848774) (lf 17114718415) (lf 1026915281966759980)) (node (node (lf 102815008776331) (lf 1022439175163199568) (lf 102815008776331) (lf 102815008776331)) (lf 100949364644900102929465358) (lf 1693419988264583256) (lf 94564442800156)) (node (node (lf 1035923583082487942) (lf 120958628347930) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9076798002144061571270) (lf 3211559) (lf 117654187327516))) (node (node (node (lf 139271) (lf 113256140849230) (lf 139271) (lf 139271)) (lf 11585104749883086422042) (lf 893003) (lf 94566925828124)) (node (node (lf 14026940559) (lf 1044959918455324698) (lf 14026940559) (lf 14026940559)) (lf 5973286981) (lf 1153052362329948336) (lf 1144026464464650316)) (node (node (lf 6375596055) (lf 828744804203675660) (lf 6375596055) (lf 6375596055)) (lf 53331750395977) (lf 1139548161054703836) (lf 1135002771930857500)) (node (node (lf 3154485291) (lf 127555698294888) (lf 3154485291) (lf 3154485291)) (lf 12765696389844702937114) (lf 3260743) (lf 126451891093532))) (node (node (node (lf 1646737) (lf 1022408384273760268) (lf 1646737) (lf 1646737)) (lf 368669) (lf 1663147) (lf 113258757996572)) (node (node (lf 7748434236364146507923) (lf 1044959919260631078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302231115) (lf 2023603) (lf 125353251864666)) (node (node (lf 999903581552459918) (lf 5682272792713718054926) (lf 999903581552459918) (lf 999903581552459918)) (lf 14430134467) (lf 17249059068) (lf 113254932594716)) (node (node (lf 97318390243469) (lf 17181671608) (lf 97318390243469) (lf 97318390243469)) (lf 52232909938767) (lf 3440987) (lf 8486529181489698734110)))) (node (node (node (node (lf 1138823) (lf 117654187327540) (lf 1138823) (lf 1138823)) (lf 8781442908838841073806) (lf 827491) (lf 3391859)) (node (node (lf 42334217805837) (lf 140752723230734) (lf 42334217805837) (lf 42334217805837)) (lf 55530505150531) (lf 7449927759) (lf 86870344499230)) (node (node (lf 14563877015) (lf 17181376635) (lf 14563877015) (lf 14563877015)) (lf 121510062301325) (lf 8121147447) (lf 918821190502694940)) (node (node (lf 774711505958748292) (lf 120958628298772) (lf 774711505958748292) (lf 774711505958748292)) (lf 122610110882003) (lf 3227925) (lf 1035940071326973980))) (node (node (node (lf 1220741) (lf 963872581281824826) (lf 1220741) (lf 1220741)) (lf 3557072917) (lf 128108608413863) (lf 3359103)) (node (node (lf 7600770206283894702214) (lf 1022431474689376278) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 127008023044291) (lf 17248936145) (lf 95666437881902)) (node (node (lf 102264984453258) (lf 1044959922616074328) (lf 102264984453258) (lf 102264984453258)) (lf 114912858267791) (lf 1007707) (lf 1144008871808172060)) (node (node (lf 7046766629) (lf 140752253567002) (lf 7046766629) (lf 7046766629)) (lf 9076798002144061472918) (lf 3473719) (lf 1144031961552699420))) (node (node (node (lf 598033) (lf 117654187360342) (lf 598033) (lf 598033)) (lf 1126004372998078618) (lf 811083) (lf 95660598853639)) (node (node (lf 1204243) (lf 124807321780260) (lf 1204243) (lf 1204243)) (lf 7047159881) (lf 958547) (lf 1026933973664432206)) (node (node (lf 105014032031895) (lf 990876589812301836) (lf 105014032031895) (lf 105014032031895)) (lf 12396644407632502259728) (lf 1720444884832141406) (lf 112155286732828)) (node (node (lf 3154468875) (lf 14765506744) (lf 3154468875) (lf 3154468875)) (lf 16913244364) (lf 3457359) (lf 139646433427484))) (node (node (node (lf 7379454317793767374980) (lf 1022425976460066828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 8389042205) (lf 7315693613) (lf 8926265372)) (node (node (lf 83572884127876) (lf 15235268784) (lf 83572884127876) (lf 83572884127876)) (lf 6107521035) (lf 1859763) (lf 125353251864672)) (node (node (lf 794653) (lf 8191029986742780477454) (lf 794653) (lf 794653)) (lf 14832836757) (lf 3416479) (lf 125351036895260)) (node (node (lf 1062946280693907620) (lf 7969930296323065118788) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 69825364451359) (lf 3408225) (lf 94564442882092))))) (node (node (node (node (node (lf 548869) (lf 9371909854331165917228) (lf 548869) (lf 548869)) (lf 1433647) (lf 140202699579551) (lf 3424613)) (node (node (lf 1812062219) (lf 1044959917515800588) (lf 1812062219) (lf 1812062219)) (lf 140200551768223) (lf 2072813) (lf 126450682527751)) (node (node (lf 711652314142883974) (lf 15235268792) (lf 711652314142883974) (lf 711652314142883974)) (lf 13893197963) (lf 8121131109) (lf 1035953267681312868)) (node (node (lf 11208532131) (lf 1153006176531857422) (lf 11208532131) (lf 11208532131)) (lf 990910679371776148) (lf 3227913) (lf 927843783054671900))) (node (node (node (lf 1335435) (lf 138546787385396) (lf 1335435) (lf 1335435)) (lf 11879686313) (lf 1859747) (lf 3408249)) (node (node (lf 918828891447050372) (lf 1022425976996937748) (lf 918828891447050372) (lf 918828891447050372)) (lf 15369609413) (lf 1958119) (lf 1134993976442454046)) (node (node (lf 50029859676187) (lf 1022435875957178438) (lf 50029859676187) (lf 50029859676187)) (lf 8707800064226900869260) (lf 7986798647) (lf 1144001175226662940)) (node (node (lf 56628540137507) (lf 8191048005539336503318) (lf 56628540137507) (lf 56628540137507)) (lf 135804250415303) (lf 3326231) (lf 113256140750876))) (node (node (node (lf 188423) (lf 963882476886474828) (lf 188423) (lf 188423)) (lf 12416516248) (lf 1908841) (lf 3506559)) (node (node (lf 139279) (lf 1022408385213284378) (lf 139279) (lf 139279)) (lf 8486466157489772093574) (lf 17248886993) (lf 139646903238708)) (node (node (lf 237589) (lf 1044959923018727518) (lf 237589) (lf 237589)) (lf 8781650092566125297862) (lf 2072701) (lf 927837185984806940)) (node (node (lf 11879653541) (lf 936849888703545382) (lf 11879653541) (lf 11879653541)) (lf 66526963769369) (lf 3547567) (lf 139646433181724))) (node (node (node (lf 1646727) (lf 1035953265466703962) (lf 1646727) (lf 1646727)) (lf 483373) (lf 1941707) (lf 9060122652)) (node (node (lf 10134659219) (lf 140752723410980) (lf 10134659219) (lf 10134659219)) (lf 14027399365) (lf 2023669) (lf 1026938371710943318)) (node (node (lf 105014031999119) (lf 104465953816588) (lf 105014031999119) (lf 105014031999119)) (lf 1728595) (lf 141304358756543) (lf 125351036878876)) (node (node (lf 12550758563) (lf 140750777417798) (lf 12550758563) (lf 12550758563)) (lf 53332690034719) (lf 3490135) (lf 963857188119035934)))) (node (node (node (node (lf 286731) (lf 1135001672419639340) (lf 286731) (lf 286731)) (lf 97318524510351) (lf 139652943757470) (lf 3457383)) (node (node (lf 11476770955) (lf 1022401787338113038) (lf 11476770955) (lf 11476770955)) (lf 139650795946142) (lf 15906676941) (lf 138546786828293)) (node (node (lf 1677910037) (lf 124809066774616) (lf 1677910037) (lf 1677910037)) (lf 12249124497688531386436) (lf 7852564533) (lf 1135033558861054054)) (node (node (lf 12013887651) (lf 140749837549582) (lf 12013887651) (lf 12013887651)) (lf 1098999269854576788) (lf 3244301) (lf 1026922976333217820))) (node (node (node (lf 7158066364012550996100) (lf 117654187327542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3691421747) (lf 128108474179749) (lf 3187075)) (node (node (lf 81604190059559036492267526) (lf 1044959918052671508) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 98530627489893313900199942) (lf 17114718439) (lf 963864887183458348)) (node (node (lf 85231410240267290920763402) (lf 140752723689542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 44535523106831) (lf 16577781975) (lf 837764092583575580)) (node (node (lf 783718705347707014) (lf 140749837615126) (lf 783718705347707014) (lf 783718705347707014)) (lf 122609976533143) (lf 3244321) (lf 1135020364117164060))) (node (node (node (lf 1237127) (lf 963883576398102606) (lf 1237127) (lf 1237127)) (lf 12416516248) (lf 15638257893) (lf 86870344319004)) (node (node (lf 663569) (lf 1022431474957811738) (lf 663569) (lf 663569)) (lf 5973286983) (lf 1153052362330144976) (lf 1135009369605242938)) (node (node (lf 2080595983) (lf 5682263784414951669772) (lf 2080595983) (lf 2080595983)) (lf 8781650092016033906830) (lf 9445872513900345131228) (lf 1026916379263352860)) (node (node (lf 15637815465) (lf 114361558761552) (lf 15637815465) (lf 15637815465)) (lf 119311374549144) (lf 3162439) (lf 138546787385372))) (node (node (node (lf 1646725) (lf 1022399588180606988) (lf 1646725) (lf 1646725)) (lf 434221) (lf 1958059) (lf 112159112134684)) (node (node (lf 10403111059) (lf 1022435873809694758) (lf 10403111059) (lf 10403111059)) (lf 15638077641) (lf 2056439) (lf 117656804851798)) (node (node (lf 855771350710796430) (lf 1044936278015803404) (lf 855771350710796430) (lf 855771350710796430)) (lf 1761491) (lf 9445881521099734106302) (lf 139646432870428)) (node (node (lf 97318390292645) (lf 999917876880851032) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701903) (lf 3342681) (lf 1144001175227154462)))) (node (node (node (node (lf 1138821) (lf 1135009369000722484) (lf 1138821) (lf 1138821)) (lf 131404458762415) (lf 6510338129) (lf 3285391)) (node (node (lf 13624270987) (lf 1022435872199081998) (lf 13624270987) (lf 13624270987)) (lf 13624729795) (lf 15906480301) (lf 139646903238684)) (node (node (lf 729113) (lf 127558584041576) (lf 729113) (lf 729113)) (lf 121509793849485) (lf 8523817079) (lf 86864908501020)) (node (node (lf 88255274378863047984037892) (lf 990876590349172756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106488855) (lf 3326223) (lf 1144016568389681180))) (node (node (node (lf 303109) (lf 1035953265466703926) (lf 303109) (lf 303109)) (lf 12550824099) (lf 57731273252903) (lf 3416479)) (node (node (lf 113810124955787) (lf 1022408384944848918) (lf 113810124955787) (lf 113810124955787)) (lf 118211393167559) (lf 17114718383) (lf 94566926450732)) (node (node (lf 86871821664394) (lf 1044959922079203408) (lf 86871821664394) (lf 86871821664394)) (lf 122609573945547) (lf 1693419988264484952) (lf 1026915279751708700)) (node (node (lf 1384489) (lf 999900282681540634) (lf 1384489) (lf 1384489)) (lf 8191327264458147414166) (lf 3457327) (lf 1035945568885194780))) (node (node (node (lf 335877) (lf 1135020364117262414) (lf 335877) (lf 335877)) (lf 105015911276699) (lf 909411) (lf 94567060045852)) (node (node (lf 11879456909) (lf 1022408385884373028) (lf 11879456909) (lf 11879456909)) (lf 7047028805) (lf 1153052362061512880) (lf 963883578881130574)) (node (node (lf 6375596047) (lf 828747003226963980) (lf 6375596047) (lf 6375596047)) (lf 53331750395921) (lf 2089087) (lf 1144009971319816220)) (node (node (lf 3020251171) (lf 17181376688) (lf 3020251171) (lf 3020251171)) (lf 12765696388194831515674) (lf 3342663) (lf 1135033558256893980))) (node (node (node (lf 1384601) (lf 124806382059532) (lf 1384601) (lf 1384601)) (lf 1024045) (lf 9224444023323630321834) (lf 117656804573212)) (node (node (lf 83417800140907063963435012) (lf 140752723427366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 6107537483) (lf 2056419) (lf 8926462042)) (node (node (lf 999903581552427150) (lf 6124994650483552600078) (lf 999903581552427150) (lf 999903581552427150)) (lf 14430134419) (lf 3195139) (lf 117653515976732)) (node (node (lf 130304007577765) (lf 140752388030558) (lf 130304007577765) (lf 130304007577765)) (lf 69825364451415) (lf 3473755) (lf 837764092583641132)))) (node (node (node (node (lf 1204359) (lf 1144031961552699444) (lf 1204359) (lf 1204359)) (lf 8781505959783715651726) (lf 843875) (lf 3424627)) (node (node (lf 80999653353768227677749252) (lf 1022399588717477908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11953832472922519257092) (lf 7449927727) (lf 927828393583034398)) (node (node (lf 12416393365) (lf 124808529952848) (lf 12416393365) (lf 12416393365)) (lf 130306155323533) (lf 8523800679) (lf 86867458637852)) (node (node (lf 8412490009117514285188) (lf 140749837598740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119311441748167) (lf 3277077) (lf 112158239719452))) (node (node (node (lf 1351813) (lf 102261024571450) (lf 1351813) (lf 1351813)) (lf 11363716796102272647188) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 7600842263877932630150) (lf 1022435872735952918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 127008023109831) (lf 17248936113) (lf 102263507337268)) (node (node (lf 1946378261) (lf 140752723837016) (lf 1946378261) (lf 1946378261)) (lf 122609573945487) (lf 1007675) (lf 95661001654300)) (node (node (lf 11342766245) (lf 101166882258980) (lf 11342766245) (lf 11342766245)) (lf 9076798001593970114710) (lf 3391803) (lf 6443188252))) (node (node (node (lf 79791760605869320014184452) (lf 1144031961552732246) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1126004372998013082) (lf 614443) (lf 95666571690012)) (node (node (lf 1543675923) (lf 1022431475628900388) (lf 1543675923) (lf 1543675923)) (lf 13490512069) (lf 974931) (lf 113258624122958)) (node (node (lf 122606218076311) (lf 1153006176397639692) (lf 122606218076311) (lf 122606218076311)) (lf 12396644407632368042000) (lf 1720444884832075870) (lf 113254932578332)) (node (node (lf 11745468587) (lf 122058542874718) (lf 11745468587) (lf 11745468587)) (lf 1826911) (lf 3211601) (lf 1144052852273938460))) (node (node (node (lf 1138699) (lf 1022431474018287628) (lf 1138699) (lf 1138699)) (lf 8388976669) (lf 8389501005) (lf 6442680327)) (node (node (lf 1237015) (lf 124808529838160) (lf 1237015) (lf 1237015)) (lf 13893214411) (lf 1728691) (lf 126452763508832)) (node (node (lf 794649) (lf 1153003977508569102) (lf 794649) (lf 794649)) (lf 16443482309) (lf 3514795) (lf 126450682740764)) (node (node (lf 8707655931444491223180) (lf 8560226106682844512324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 69825364418639) (lf 3440993) (lf 9297996777246626889772))))) (node (node (node (node (node (lf 90119) (lf 94564443177004) (lf 90119) (lf 90119)) (lf 1360147563759878182) (lf 140202699514015) (lf 3457381)) (node (node (lf 2885902347) (lf 140752723214348) (lf 2885902347) (lf 2885902347)) (lf 105015844126878) (lf 1941709) (lf 126452897726492)) (node (node (lf 7895918115861830975622) (lf 124807724597316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 927853687049044106) (lf 8121131061) (lf 125353252028516)) (node (node (lf 11476967587) (lf 101166882078734) (lf 11476967587) (lf 11476967587)) (lf 1098999269854691476) (lf 3260681) (lf 963872580610506780))) (node (node (node (lf 1597579) (lf 139646433230900) (lf 1597579) (lf 1597579)) (lf 11879686289) (lf 57731139018789) (lf 3424633)) (node (node (lf 918828891648401540) (lf 1022431474555158548) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412634141899923931268) (lf 2089199) (lf 94566925893676)) (node (node (lf 50031738724379) (lf 124809335324742) (lf 50031738724379) (lf 50031738724379)) (lf 8707854109071898132620) (lf 7986667575) (lf 783720896249823260)) (node (node (lf 56628540203047) (lf 1153006177068728342) (lf 56628540203047) (lf 56628540203047)) (lf 119311441649815) (lf 3162395) (lf 1026933971449659420))) (node (node (node (lf 319495) (lf 1026932871938179148) (lf 319495) (lf 319495)) (lf 1515688) (lf 66527500755045) (lf 3539327)) (node (node (lf 5435957263) (lf 124806919045146) (lf 5435957263) (lf 5435957263)) (lf 8486466157489704943750) (lf 17248886961) (lf 117656670355510)) (node (node (lf 237581) (lf 140752723886174) (lf 237581) (lf 237581)) (lf 8781587041621250719886) (lf 1711436586065756268) (lf 963865983540641820)) (node (node (lf 12416524453) (lf 12752191664) (lf 12416524453) (lf 12416524453)) (lf 12691792317210438467608) (lf 3195205) (lf 125351037239324))) (node (node (node (lf 1187973) (lf 1144052852273938528) (lf 1187973) (lf 1187973)) (lf 483357) (lf 1941675) (lf 9060139036)) (node (node (lf 10403094675) (lf 124806919143462) (lf 10403094675) (lf 10403094675)) (lf 14564270277) (lf 2007267) (lf 1026938371845161046)) (node (node (lf 122606218043535) (lf 936849886958714892) (lf 122606218043535) (lf 122606218043535)) (lf 6107619411) (lf 140204310257855) (lf 126450682724380)) (node (node (lf 12550758539) (lf 972891881070067792) (lf 12550758539) (lf 12550758539)) (lf 53332690001999) (lf 3178841) (lf 9371909846634584522782)))) (node (node (node (node (lf 548875) (lf 95663954493486) (lf 548875) (lf 548875)) (lf 105015240155303) (lf 139652943691934) (lf 3391851)) (node (node (lf 13624254603) (lf 124806382075918) (lf 13624254603) (lf 13624254603)) (lf 4765294659) (lf 15906676909) (lf 138547391594524)) (node (node (lf 204823) (lf 15235514552) (lf 204823) (lf 204823)) (lf 12249124497688531386380) (lf 16980549861) (lf 138547391594616)) (node (node (lf 8338730055520019054755) (lf 972881982646845454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1761367) (lf 3211535) (lf 1035930175722176540))) (node (node (node (lf 1089541) (lf 6443188278) (lf 1089541) (lf 1089541)) (lf 3959873587) (lf 9003074085041039229124) (lf 3219847)) (node (node (lf 81605370651179753903570950) (lf 140752723279892) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 98531217785703672605851654) (lf 16040911055) (lf 94566926204972)) (node (node (lf 85232590831888008332066826) (lf 1022435876628267088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 52232104501263) (lf 13872496543863466164312) (lf 918828887084204060)) (node (node (lf 8486285992611741450374) (lf 101166882177050) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 135804653068439) (lf 3178789) (lf 1144027563506122780))) (node (node (node (lf 1368199) (lf 8412679181188222074958) (lf 1368199) (lf 1368199)) (lf 12416516248) (lf 1049465172316979368) (lf 86870478536732)) (node (node (lf 9731956877) (lf 1022435873004388378) (lf 9731956877) (lf 9731956877)) (lf 7047028807) (lf 1153052362330144944) (lf 927853682350473292)) (node (node (lf 6375596059) (lf 828743704692031500) (lf 6375596059) (lf 6375596059)) (lf 1712209) (lf 1153060609606975724) (lf 1035923578652311580)) (node (node (lf 15637881001) (lf 118759605272664) (lf 15637881001) (lf 15637881001)) (lf 12765696389844703002698) (lf 3211591) (lf 139646433230876))) (node (node (node (lf 1253521) (lf 1022401787203895308) (lf 1253521) (lf 1253521)) (lf 434205) (lf 1859787) (lf 112159246352412)) (node (node (lf 12013756563) (lf 124809335062566) (lf 12013756563) (lf 12013756563)) (lf 15638143177) (lf 2023651) (lf 1135024762768031830)) (node (node (lf 999886538786652302) (lf 140749837533196) (lf 999886538786652302) (lf 999886538786652302)) (lf 1728707) (lf 9408965512754617893054) (lf 102258474139676)) (node (node (lf 97318390292621) (lf 140751985377368) (lf 97318390292621) (lf 97318390292621)) (lf 53332689936415) (lf 3359067) (lf 1134993975838244894)))) (node (node (node (node (lf 1204357) (lf 112156629106740) (lf 1204357) (lf 1204357)) (lf 7010555477762724118670) (lf 6510288977) (lf 3482023)) (node (node (lf 11476885643) (lf 124809334865934) (lf 11476885643) (lf 11476885643)) (lf 8338874188302428700867) (lf 1957999) (lf 139647037456412)) (node (node (lf 10268893333) (lf 17181376611) (lf 10268893333) (lf 10268893333)) (lf 121510062301381) (lf 8121147495) (lf 86865042718748)) (node (node (lf 88255274414891845003001860) (lf 101166882127892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 52232641372183) (lf 3178773) (lf 963882476215304220))) (node (node (node (lf 565253) (lf 918836585008037946) (lf 565253) (lf 565253)) (lf 12550824083) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 113811198828687) (lf 124806919012374) (lf 113811198828687) (lf 113811198828687)) (lf 118211393151171) (lf 16040714415) (lf 1135001673023848492)) (node (node (lf 102265185853586) (lf 140752723771472) (lf 102265185853586) (lf 102265185853586)) (lf 114912858300559) (lf 1024123) (lf 94566053412892)) (node (node (lf 2751782949) (lf 140749837647898) (lf 2751782949) (lf 2751782949)) (lf 9076798002144061571222) (lf 3424565) (lf 117655797940252))) (node (node (node (lf 204817) (lf 1144027563506221134) (lf 204817) (lf 204817)) (lf 102816351084699) (lf 909387) (lf 95660598853637)) (node (node (lf 14026940557) (lf 124806382256164) (lf 14026940557) (lf 14026940557)) (lf 5973352521) (lf 1153051262549885104) (lf 113258623877198)) (node (node (lf 17044242358287) (lf 7674539165976971395084) (lf 17044242358287) (lf 17044242358287)) (lf 101553310987325458780586000) (lf 14093884496544902529118) (lf 3624304668)) (node (node (lf 3154468899) (lf 14765506736) (lf 3154468899) (lf 3154468899)) (lf 104576584825607806998102042) (lf 3375437) (lf 1144040757645852700))) (node (node (node (lf 1646745) (lf 124806918930444) (lf 1646745) (lf 1646745)) (lf 1024029) (lf 8389501029) (lf 8926216220)) (node (node (lf 10182728842672787832836) (lf 12349472867) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6107553867) (lf 2056371) (lf 138547391594586)) (node (node (lf 253981) (lf 828744804337893390) (lf 253981) (lf 253981)) (lf 14832787653) (lf 3227907) (lf 6040240156)) (node (node (lf 130304007577741) (lf 972885284402954308) (lf 130304007577741) (lf 130304007577741)) (lf 52232909938719) (lf 3490139) (lf 1135001672419278892)))) (node (node (node (node (lf 1335431) (lf 6443188276) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 1876195) (lf 3506547)) (node (node (lf 81000833945388945089052676) (lf 1022401787740766228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15369543875) (lf 8523735119) (lf 86870344810526)) (node (node (lf 14563877013) (lf 15235514558) (lf 14563877013) (lf 14563877013)) (lf 121509793800333) (lf 8523800663) (lf 86867861291036)) (node (node (lf 1026913085091496068) (lf 140752253517844) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122610110881991) (lf 3162391) (lf 1144026463994478620))) (node (node (node (lf 1613957) (lf 1035930175722487866) (lf 1613957) (lf 1613957)) (lf 1396180759362289702) (lf 9076870068535266394278) (lf 3408255)) (node (node (lf 7600842271574581174406) (lf 124809334931478) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7896134315035445444742) (lf 17248919785) (lf 113258623778868)) (node (node (lf 1946378253) (lf 124809469722718) (lf 1946378253) (lf 1946378253)) (lf 131405666967695) (lf 2072827) (lf 95661135872028)) (node (node (lf 11879653543) (lf 104465954013220) (lf 11879653543) (lf 11879653543)) (lf 1777753) (lf 3506491) (lf 126450683035676))) (node (node (node (lf 1187975) (lf 1144031961552781398) (lf 1187975) (lf 1187975)) (lf 1126002723126591642) (lf 109412288176133264657432618) (lf 3489890309)) (node (node (lf 1812111379) (lf 124809335046180) (lf 1812111379) (lf 1812111379)) (lf 14027399367) (lf 811091) (lf 1135020364721520718)) (node (node (lf 105014032031887) (lf 828752500785184780) (lf 105014032031887) (lf 105014032031887)) (lf 14027448525) (lf 14093884496544902529118) (lf 117653515960348)) (node (node (lf 11611234467) (lf 17181425848) (lf 11611234467) (lf 11611234467)) (lf 53332690034775) (lf 3244369) (lf 963857187447668766))) (node (node (node (lf 1006739467) (lf 1022435872064864268) (lf 1006739467) (lf 1006739467)) (lf 105015911243935) (lf 8389500973) (lf 9060483100)) (node (node (lf 84023517438318590189256710) (lf 124809066709080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 13758980291) (lf 9224480056518695862450) (lf 138547391594592)) (node (node (lf 794641) (lf 828747003361181710) (lf 794641) (lf 794641)) (lf 14832672917) (lf 3383707) (lf 8053506076)) (node (node (lf 1062946280693907596) (lf 8560262135479863541828) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 69825364418591) (lf 3490145) (lf 918828888426643500))))) (node (node (node (node (node (lf 548871) (lf 1144008871808548908) (lf 548871) (lf 548871)) (lf 1360147563759878158) (lf 139652943757518) (lf 3359079)) (node (node (lf 9597722763) (lf 1022398488803180558) (lf 9597722763) (lf 9597722763)) (lf 139650796044462) (lf 1941677) (lf 8926461980)) (node (node (lf 963857191877664902) (lf 124807858815046) (lf 963857191877664902) (lf 963857191877664902)) (lf 1679437) (lf 8389566565) (lf 1135032459349426276)) (node (node (lf 12013838499) (lf 104465953832974) (lf 12013838499) (lf 12013838499)) (lf 1098997070428668052) (lf 3326217) (lf 102260621656092))) (node (node (node (lf 1335443) (lf 1144052852273938484) (lf 1335443) (lf 1335443)) (lf 797232803100295312) (lf 107598678076773038304280644) (lf 3449251)) (node (node (lf 1171471) (lf 1022435872601735188) (lf 1171471) (lf 1171471)) (lf 1630279) (lf 1958095) (lf 837764097616855084)) (node (node (lf 50031738740763) (lf 1022439174492110918) (lf 50031738740763) (lf 50031738740763)) (lf 8707854107422429315212) (lf 17114783975) (lf 94561490010140)) (node (node (lf 88859811084653856798556166) (lf 104465953898518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122609976631495) (lf 3195163) (lf 1035941170838618140))) (node (node (node (lf 581639) (lf 1035940071327137868) (lf 581639) (lf 581639)) (lf 1515672) (lf 66527500754985) (lf 125353386082309)) (node (node (lf 139277) (lf 124807321698330) (lf 139277) (lf 139277)) (lf 4899528773) (lf 15638077617) (lf 927843786745823290)) (node (node (lf 1302559) (lf 140753059471464) (lf 1302559) (lf 1302559)) (lf 8781650092566125297806) (lf 141304224719069) (lf 95663551791132)) (node (node (lf 15637749925) (lf 107764488994884) (lf 15637749925) (lf 15637749925)) (lf 12691900407449987383320) (lf 3227973) (lf 126450683084828))) (node (node (node (lf 1253509) (lf 1022395190134030348) (lf 1253509) (lf 1253509)) (lf 1024059) (lf 1958115) (lf 102263507337244)) (node (node (lf 12013707411) (lf 1022425978204897318) (lf 12013707411) (lf 12013707411)) (lf 15638012101) (lf 2007251) (lf 1035945571099918422)) (node (node (lf 122608365592727) (lf 972878683977744396) (lf 122608365592727) (lf 122608365592727)) (lf 6107586627) (lf 140203773386943) (lf 8053489692)) (node (node (lf 1417261) (lf 999913478834339920) (lf 1417261) (lf 1417261)) (lf 69825498701911) (lf 3227993) (lf 86867861782558)))) (node (node (node (node (lf 548883) (lf 95663954509870) (lf 548883) (lf 548883)) (lf 97318524477583) (lf 53332690018385) (lf 3457387)) (node (node (lf 10403045515) (lf 1022425976594284558) (lf 10403045515) (lf 10403045515)) (lf 13356277955) (lf 16980484301) (lf 138546786828295)) (node (node (lf 5972893719) (lf 122058139525214) (lf 5972893719) (lf 5972893719)) (lf 12249124496039062568972) (lf 2072821) (lf 1144052852743716988)) (node (node (lf 1351717) (lf 828744804740546580) (lf 1351717) (lf 1351717)) (lf 52232775721031) (lf 3244303) (lf 102262634922012))) (node (node (node (lf 106501) (lf 138546787385398) (lf 106501) (lf 106501)) (lf 3691405347) (lf 9003074085041039229092) (lf 3375485)) (node (node (lf 113810124972175) (lf 1022401787874983958) (lf 113810124972175) (lf 113810124972175)) (lf 98531217821732469624815622) (lf 16040911023) (lf 94566926254124)) (node (node (lf 102815008776339) (lf 124809335406672) (lf 102815008776339) (lf 102815008776339)) (lf 100949364644900102929465414) (lf 1693419988264583272) (lf 94564040146972)) (node (node (lf 1035920284480454790) (lf 104465953931290) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 135804116066455) (lf 3260709) (lf 117653784674332))) (node (node (node (lf 1630343) (lf 9371909873022863589454) (lf 1630343) (lf 1630343)) (lf 1531963) (lf 909421) (lf 94560953008133)) (node (node (lf 11879456911) (lf 124809334964250) (lf 11879456911) (lf 11879456911)) (lf 5436416069) (lf 1071986469257216176) (lf 112159112298572)) (node (node (lf 2080563215) (lf 990873291277369356) (lf 2080563215) (lf 2080563215)) (lf 53331750412365) (lf 1153060609606910172) (lf 95665565057052)) (node (node (lf 1400875) (lf 122058140155998) (lf 1400875) (lf 1400875)) (lf 12765696389844703002650) (lf 3227975) (lf 1144039658134208540))) (node (node (node (lf 1384593) (lf 1022407284762116108) (lf 1384593) (lf 1384593)) (lf 1024053) (lf 1859755) (lf 113258623778844)) (node (node (lf 14161240211) (lf 1022439172344627238) (lf 14161240211) (lf 14161240211)) (lf 1663051) (lf 2023635) (lf 8926265434)) (node (node (lf 999903581552459926) (lf 140752253452300) (lf 999903581552459926) (lf 999903581552459926)) (lf 1728659) (lf 17249067261) (lf 112155286749212)) (node (node (lf 95119232770189) (lf 122060556140638) (lf 95119232770189) (lf 95119232770189)) (lf 69825498701855) (lf 3391835) (lf 1144001175227203614)))) (node (node (node (node (lf 1597573) (lf 117653784674356) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 1585320401457315920) (lf 3359091)) (node (node (lf 13624369291) (lf 1044959917650018318) (lf 13624369291) (lf 13624369291)) (lf 1613893) (lf 8523735143) (lf 774706006252159006)) (node (node (lf 12416393367) (lf 17181728952) (lf 12416393367) (lf 12416393367)) (lf 114912724033677) (lf 8121147479) (lf 837756396002066460)) (node (node (lf 125905692565667) (lf 104465953882132) (lf 125905692565667) (lf 125905692565667)) (lf 103367511432038939215151174) (lf 3195157) (lf 112156629106716))) (node (node (node (lf 1155205) (lf 963872580879171642) (lf 1155205) (lf 1155205)) (lf 102266595197074) (lf 108203214782563297027211302) (lf 3506557)) (node (node (lf 6420178585566483398790) (lf 1022425977131155478) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 127007486173379) (lf 17248936169) (lf 1144008872278605868)) (node (node (lf 102265185853578) (lf 1022439175700070488) (lf 102265185853578) (lf 102265185853578)) (lf 122609573945543) (lf 1040507) (lf 1135001672419213340)) (node (node (lf 7046766631) (lf 972881983452151834) (lf 7046766631) (lf 7046766631)) (lf 9076770979996205891734) (lf 3424567) (lf 1135024762163740700))) (node (node (node (lf 335889) (lf 1144027563506270286) (lf 335889) (lf 335889)) (lf 1126004372998078634) (lf 909355) (lf 95666437472284)) (node (node (lf 14027202705) (lf 124806919127076) (lf 14027202705) (lf 14027202705)) (lf 7047094345) (lf 974965) (lf 113258623926350)) (node (node (lf 87421577519247) (lf 7969687071156861091852) (lf 87421577519247) (lf 87421577519247)) (lf 12396576851988690042896) (lf 1720444884832141422) (lf 102258474123292)) (node (node (lf 3959808043) (lf 114361961480272) (lf 3959808043) (lf 3959808043)) (lf 16980353229) (lf 3457357) (lf 138546787581980))) (node (node (node (lf 1646761) (lf 124807321583628) (lf 1646761) (lf 1646761)) (lf 8389042221) (lf 7315693645) (lf 9060433948)) (node (node (lf 10268876947) (lf 15235219632) (lf 10268876947) (lf 10268876947)) (lf 6107521091) (lf 1859795) (lf 125351037239301)) (node (node (lf 794655) (lf 855766402102116366) (lf 794655) (lf 794655)) (lf 14832836805) (lf 3260675) (lf 6442893340)) (node (node (lf 792728653582860428) (lf 972886383914582086) (lf 792728653582860428) (lf 792728653582860428)) (lf 69825364451407) (lf 3375457) (lf 1144008871808237612)))) (node (node (node (node (lf 1597575) (lf 139646433181748) (lf 1597575) (lf 1597575)) (lf 8781505959233624260750) (lf 1892579) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1022408384810631188) (lf 774698310208405636) (lf 774698310208405636)) (lf 13758963909) (lf 8523735087) (lf 86870344859678)) (node (node (lf 14564139161) (lf 124809335308356) (lf 14564139161) (lf 14564139161)) (lf 130306960629901) (lf 8523800631) (lf 86869471903772)) (node (node (lf 1026915284114751620) (lf 828747003898052630) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 135804653084887) (lf 3211543) (lf 963883575726948380))) (node (node (node (lf 1105927) (lf 1135009369001033786) (lf 1105927) (lf 1105927)) (lf 1396180759362289686) (lf 8781695141208057757862) (lf 3441023)) (node (node (lf 1187857) (lf 1022439171270885398) (lf 1187857) (lf 1187857)) (lf 8486430125394151096454) (lf 17248919761) (lf 8926265396)) (node (node (lf 237595) (lf 127558584336488) (lf 237595) (lf 237595)) (lf 122609439694991) (lf 2089211) (lf 837765192095219740)) (node (node (lf 12416524455) (lf 140749837729828) (lf 12416524455) (lf 12416524455)) (lf 66526963769431) (lf 3522875) (lf 8053800988))) (node (node (node (lf 1253511) (lf 8486529212276024311894) (lf 1253511) (lf 1253511)) (lf 9224227823600260169882) (lf 1958125) (lf 8925904924)) (node (node (lf 1812127763) (lf 1022439172210409508) (lf 1812127763) (lf 1812127763)) (lf 14564270279) (lf 679987) (lf 117656670437462)) (node (node (lf 122606218076303) (lf 828753600296828940) (lf 122606218076303) (lf 122606218076303)) (lf 14027448465) (lf 141304358953183) (lf 6040223772)) (node (node (lf 12550774955) (lf 140750643200068) (lf 12550774955) (lf 12550774955)) (lf 53332690034767) (lf 3342673) (lf 86867861471262))) (node (node (node (lf 1812045835) (lf 124809334849548) (lf 1812045835) (lf 1812045835)) (lf 140200551866543) (lf 7315497005) (lf 125353251864604)) (node (node (lf 118208171548823) (lf 15235514544) (lf 118208171548823) (lf 118208171548823)) (lf 13758980235) (lf 2007157) (lf 139646903238752)) (node (node (lf 10625756948515482959888) (lf 855768601125404686) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 16443482261) (lf 3178761) (lf 138546787041308)) (node (node (lf 1062944631225090188) (lf 999920076843630662) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 140202699579599) (lf 3514795) (lf 963864884297777196))))))
set_option maxRecDepth 524288 in
private def p16182 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3d2156c04705590abe02382ae8557011c15542b1808e0ac22acc5370ab1180631986008b0318ec2c045ff8c76181a008c613002116be30985ae8b23184c2c845d18c2617422bac61f0ae9171e30f85c68b33187c2cc45cf8c3e173a2f1c5ff0bc517ae30a860e8b93189c31245b58c4e16d22e0c5c10b91177e2e085ea8ba717042ef45c58b82174a2b9c62d0ae5169e31685c48b0f18b42d344e18c3a13822c0c61709c11176308845c80b7161c02d457f8b02016a2bbc57f00b500462bb80108aeb15d400845738ae600422fec5370bf9094629d82508a8b14d42a243d18a720f421eac53907a90f3629c83cc879f14e41e743d38a720f4a214c419085129f60258a7c950714fc5414a69809229a24efc41f13bd2a561ae8a94952312145484a618a7e2982318c53f0c6128be0dd8a2e940714f45014a4b883a292a1cfc04f073d290e0ef8a42946f12d451b4a2580722892511c039144506ae02681aa835f01340d742c1809e0b0215fc04f057d0af602782bc8587013c16142c5809e0b122b5c53f0ad515a629f85688adb14fc2b6419b8076066a12fc54104bd028e01b80a2814300dc050418d8846063214ac421052903e601c80f88177012405d4441883e1102082c04b0209041e0258106817b012405e40b7809202da05cc0490171029601b80a48207012c081442f883a10ba21fc41f087d10f620f843c8877107c21d4199807606620cec03b0339067e01d819e854b00f415242578a82095a12cc54104b1096e2a0825a84bb150412e4431883a10c22a8c53d0aa1153e29e854e8a9b14f42a6454b8a7a152a54dc049153507ee24381fa835b01340d64a9f816e024454ec09308e50dce23781e503c613f41b8c37106e600aa014c02900420c1254dc0d1066a024c05c4a9985e20d3c1984a9786d60e1a08fc11f04850d262538348952b129c17d83469527006400d81328fdb1fb40ba81770f951fb63f681790e412a46253835d09a127fe15489fe886b106c24d8523034a10d2547c5a502552a361b283f3079d176630a85d895170fcc2aa439b873613f2544c5b9150d07ee01b803b0442076c0fd4a87845608f2478c1b511e12146428805a950b082c108825e950712942b549df894610f24dfc9bf084a277a540c40314c1181630a86048b07187c2c1805a8c07180c31386348c5717942cec62b0b3929fe30585f28c3318cc30c84e08b2f18b42cb485780b6026c428c5890b01213e06d80fc9097212c1ee83df07c2213a425c84b10ae0fc442e484b87e60fdc42543fb90a20fec42c485590b60f9442a484987ce0fac4244a7d8232040a53dc23f0c7e16de31385b68feb09b413887f48c37189c30d84e08bcf187c2f34a798bce187c2d545898c5a1622426c3f307ee213253bc3c70b0b016c2c285e894eb179c30f85dc94e7012410f438b81a201e209bc11f00f104d609b802102690e0e1c184e7071529c629f8527095615aa531c53b0bdd1786531856a8b87189c2f045bf8b8616fa2dcc5b90c1718543054a6f86ca0f741e64a6d8a76049c1f183d0946b106c51a4a6b8a36125c2aa4a69819e02e2533c35d0689169631585a494cb161402d4a6389e2095a307c60f08b9298625285688c6314a42b445798af218c251ec53905e611ec51e4a5f83c211ca31cc2a3064117b631d85ec8ab714dc2ad45fd893a156a2f7c51f0ab115f629a86390c7a15f42bc862f0bde297a2bdc57b0bf9297e1e883cf08a213642a24a5d81d604ca52cc48308e50dbe52c882086db0db41b7802a94b71504140856c94b305e43b343b98a820a04252856c87670ee427783b294af127c2abc5370a3e155a180c303060200aa52ac5370a8a28c4529c5370a36125c2ab4437883610da528c41f095a0aec2958440949f0bec51f4a4d8ade15aa525c1c1037610ba0d6c41f084606b22fac57b0be9292623d8a4787ee14dc52285450c5e15f42f68639142129161fb82f5093a14dc26b84d90aaa28641e642ff8c6617ba17ec2ff05fa00aa50cca190bdd290e24881f88c13182431f4a418842108c01545d78c2a175a51fc493144d28f631e85790bde18e42be862f0a8a13641e64a3b8a6e155a51cc41d0a1a12242174a37816a078413e821a946328c431c46098c4e1822123c24708b928d615484368aab14dc2aa4a338bda28c631d862e8abb14dc2ae8a31041116ce30a85b2946316cc30a8640945f01340d584af144116163098584873f0a3c15f420d807606ec0c1819c81d301340de820d0355039e07480e709f9014e02b805300fe026a1ccc399073e13f2516c039023601e2515c1bd037607e2514c2db05ba0c82513c54103be11ca512c0e5023603e21d3c3a9074e13f2511c0e501f1027e01b809e944306ec0268183035d06c6106804d037a06c22e5c62b0b95287e0ef81ff03f2097404480d30141287629e84890a1a153250dc4b5069528662bc863c942f0d3c178830c942b0ad40154a1382de08440b6442d883a10b2508c537093a0bd42aa84db0799283e50285f6941b107415184308b7718cc2dd4a0b869e105a306c5370bda17bc2be85790c5e18f42a2844f0aa911fe29b85590c7a15e42f782f308fe183426e83cc8c1b14dc24f81d10aae117431e82478c661832122c24700e60912504c3bf0a2e281e2828530940b18ec31c4a038a1e1542162c2930589) (q (ReplayFast.packedGroup 6 0xbb42268ab9839a2432544c33b01710e7620f8421073a0b0249dc523086a0694544465b8cbe198c03c46578cae196c03c49359276105449a4315862a0b8c1524aaf848a243248fc039155d237648f88dd084a24fa493c8d7084a24120e2c1c503390fee2a9884b07f522fe4938937072622fa557c0e5151702245204a618ade298253ec50d0aa128ce1f983e1107120de41b83e7107516162c283c4891b12342164a0d81c603e242bc1bf035d21460c181988a97143c2a5475381a6027a1cbc365072d1d460ce820d038e10f23a7c23303c6095a3a6c441157210ea3a5c431038e10b2103c5ef040e18fa042c73b010a1d2a392cb350c4118c62b78630810b1d3c287873b09061534042826b0e491d2e13787508e8b0584206474384ba058414547418a2e2ce226ac3650e79134e26a845f09a51cfe1b2860d8a3a183239ec545146618ea32cc4b1080a296a32ac517077e15142ffcaaf0a59175615d8aeb092a0eec2208a7d0382009c0d54107822e041a26ec5ff0c5d125615d852b0761113e28e8a8a86a70bc4197435187ae280a187c08904b50c362888a0c821315bc2a6408594061d242b787530a2612542a38085167e2d1a042c7530a261d2459f844302120214227845108ee28ec3a5863f0c7a10bc2da85b70b920bfc0c7873b0a620efc1e18ac50e8e213c1e884df06d2048411d826101ea1cfc2ca81df04b6167439e828b162208fa084c3d70e810216221851303ce1d24186834d06a60d3c1a88743094e133c1118225092a190431f863d0b920bfc2ea80850e8a2a043a340858bae110c29b86590cae195432d874705e62cec1e884dd15d21d342228447092e1d2c2f5842d010a0a5c150830f00f2026c08488508bab144c59f840f0a6112565628558861b110c28987490baa115424a8497093a1d343a1830d0ab20f9c5748744861b110c3a486590caa190431e86430bae0bfc2bd830b061a0a5c169842d0e961124562874707a2105c03f88568bab110c28985370e92196432a85d516820a5c169842d0e9610642248ac50e8e155417986410c8617ac186857b0102105c42bc3c302fa215a5a0cb410bab144c2ea8a0514752d26295843a968f18fc2e4852e8c6312943184b4595fa28ea2c0c22b0b012d0e2b78a1c96830c2c1798746967f1d3c282873a967b2b241e64b3b879a0f5c179874096730efc2984ac587c21d1a27dc4fb165e2b1412e4b3786d60f2a300c6010c452cd650285549667021c066809f014202e405b8b2385f612d45914b318b8a164a18fc31f062611ca597c23303c609720d3c433034d2cb608b81bf0491036e063802f0086036c2bf85971657050407a4b2981ba04ec07a4b27889a10c4240844c8b4717142d14b25895615b2591c49315bd2c860758a7c963f0b342c1431b88c611c40fc431186220c6c2394b1d81da13f258dc0db01e92c661d283ca962f06ec0d54b1581120282589c09502652c460a38614961f01f4056809d161b16242c640b9810e033405c4aff811603540504a1586e22bfc1d8810114292c2e0e1819c8afb0f842be4b09850e02d41444abf87e62afa1cbc517077e0f741cb4b0784ca1daa213c603084d2c1604180ac96070f5c2b84b0185aa24ca126c06f00da093257fc37107690a3e16d828e95fb172431f4afb83e2066a395c26104d609b43954af98422033c113424380ea090a565c25d1596096257bc1df15e62bb257ac1df04b52bce274825c8b3f165c2cf4af1811204ca577c08f02652b6e1158ada8ab703ac08240a983a202a226bc6430c6e156c2ac844f09ae1512576c4910a992bae2568ae98a560aec21d4ae78322142c2144ae58456186a56ac45b04a12b4e5698ad50a992b8e0ed81fc95c3076c10d4adf83b611ca56ec30108e528c62a28a310ab1116622c83cc840b069410245b98b7208f256dc41b0a46186a2bec57d0ab129b60f2825a824f08b4093825108b629b2103c5c90a6102a605484a1040d2b66280847a95af11c40fe4ad588be119429f4ad389c613a42b5846b04ad2b4603882a4959f12d42394acd83be095a565c1e105152b262fa86430ab12afe2898abe958f11d42838544958b07941b64ac38116027a560c5130ab12afe280860d8c1a0f3422884550a8a28c42aa45e3940a0f3422a8554879f17d41e744e18bc6138255ec61b0be20f3255dc36b0701040e08183b6957307040d5411b8236090a55bc2ff0799170614d85c100b52ad60f0821e956717d42704a8d89122a32558c08f016d2abe2bc8622955b045c0814aab8a0611142974aa98b9217c2553c3970b8617c2552c1b70b052a8e08d80f89543078412b40e781ce03e254fc59d0aed2a36286842c8c73122c31c4a85811e02e2540c2f30c1d11ee23d854494df122c28882a3085929562808a4d88f628445198544943f034405e454b891e0f5c2a54a1186ca213e17983cc8c770bd41e6463388f62952316c3bf0a59189e2588568851f0a3c160462582c204ca30fc541143d17860248a9e8abb127c2ae453f8a7e178230ec3f71421185e2a08a848c2b010c42746138a7e2a02308c5371519183e29c8a6e8c0f14fc52645ef8a6e17ba213c419084d03ce01880f2832700cc0c941958066065214dc0350535026e017809a813b00bc04e40fd808603f2055c041015502b602080ac834f01140d340f58062) (ReplayFast.packedGroup 6 0x7f2607c48703f910de24b8436840b0fcc3f141838442060a0e8c1d104092e2608a8b8898170aec29584ad0e99202e605880a981b124452184c5085d300624185509017202c13a873097ff12945fc485985762bac261834887fb0ff442c481198022042411cbff104609b43e54c0b84e609c43e54c09834a10da22cc61b05fe1162603c3f315921842602c49f1475300e50c863a94bf12a452f4c0184c209943b04bff84ea2ff6137876097f7112c2674bf98a52100c52d4bdd890a0d745ee4bf786ba0bec1914bf5953e03f25bdc283080a2dea570c09515c12fce5e4874c97e32fa431085818a3216025f5c4ab08752b7e24881f115bd12ce29484b317d528be2028a2e97d7100c5f54bef807a00ec2184bed89662fae141856c97d314642984be7930e053c4d34be589520a2a5f1c26f04ea1daa5f0c1e104fa096a104c045008208225efc04d009e11020c6c18f0319161e2c3812a960f00442d04ae1963a04e210ac261160d060e0ed821515c2060c0fc4bdd85f60c92572c51915c92f6e29589de97b301cc036822697af0a441824bbd977a26a40a9897497ab063c11d4bd3811a02825e8c143028a25325e7cb75011207fa5e6c0d301491fde5e5827104da1fda5e5c76b136309ac39c4999936204ec4cc4bc9809e0ae40154bc781aa2e7a10ac1fd171a0852570c1fd171a2b825e2c04b009205ca5e1c4310e9606625e0c1e104fa097a55bc44f06ca0fcc55b863c977f02240514b8b812e04ca057c0af06912e26071810496c311d428384288b7306942dc830f888a10d2013c023004e04ca045c0a301160c3a532c5190a5d28562008a149467011c53242078a26081a1b9c54106e520de519883681b7043406d40c5818a2d825c2c0c517092e0e1698b829697044c5a54a8b806e2a2a595c11116552c3e0608b0e834f06dc0d34b7f87de17ba555c5151555059619d81648857071c21540cd819a2e225b6c115171510e60e0843895f711845b6461583862bea085c10b0c29184e29486128c0f12943034b53810e2dfa592c0cd16a528be2938b2486a3123c1a84183830628ba1cfc2db073d2ef60a7815113112eee1108ae297730fdc1e84bb787a228642aa4137839204da54ec1c30331287e06a80a482cb059450f4091819e02ec0488a9c976b10041d94bb381a20cec542c15f15092ec624384ce800f00d42e38583000e0a6a5d7c0d3173d2ac60678ab0975b11ac238834a9757035418c8b148157052c0554ba981a202ea04ac097012a11ca5d3c09706092c5e0c18b16974b129c17d848508e52e8e2948a82974312cc141856a86170bc4185421d85ba0afa10ac21d08d6085253ec48914f92e7e044809e9637042c58d4b9d890210ba58ec0ef16392e6e03e8b9a861b122c1864b9b81820272188c31101412d860418b8495130594544420181aa2d820fbc1f708ca080258cc11916312e662d182ae885710ac0ce4b97829203f2216c481085910e621c81ae972b0b841604b93833212340ce4b91863a02825c7c07f01390b2616482aa815b01f406080ac971b021c06680a09717038c0b18104971302e413e8b52970f0ba41e54b1f808e2c7a0c3c187046d2ca60e6844c90a30444594408d8116023423941bb837621425c2c32b015905560aa8b0496bb00c45ae4b83851a10cc1564b8182ba2ac25bfc0cd013d0cf619a833d08e52df6163828d05560a6c2d385cc96f712c42b6455b82b6156a53cc17f14f20f120dac1b503020652532c5d114ca000c155420b86c2121419340918122082c05d40ab810602aa4a5c143027e252a5bcc50d03392dde0a2813f10d92dd60fc81ff01a602825b9c39311812dae49c841112852da60478a4096af233420a88ca95172d5c54548f191ae08e4450489181862242469c8d311e223825b2c1130222229a5aeca650b3603d20f8c24503e223da59cc0cd010e02da0f8cb5d048a2dac27c824509ca2dcc0f8846f16ba0974210841d092215445b48b6316ca10744898927167209843c54b7389222db623781ff161607f25aec46f09222d745b681ff038607f25b6c49116ba01bc272855116ca119c58a831916da070c2674b6d88de088c0fc4b5d883a1244237842316da2d740698b7296bb1244272855116ba124420e846f08462dca5b7c03b006e07fa5b4cb65048a1244237841d0846018c03b8b6916da2dc45b78b73833a07fa5b7c1f116de244c46b823916712dc60a2814310ea2dbe48f88a096db11bc20e8423033a07e25b5c13f11892da627c846f04ba091424884e50a9a2d9c2b78221050e240a5b3c24511ed2d96122849109ca153426288f6961710742118b0a96c70f5c1524b618632028259cc41d083e2ce43b348d3837206dc4694b5f828604fc44e4b5d87ae2c525adc0c7019621ea5accb3f0f912d460a18b5096af006402e80a096ab24cc20a893896a7021c05d4a2b945606ba5a8c14510d10e7616f839c969f2d3c496841112612d3e20a8413126d2d3645384151149226e451839311352d2e086811111762834453462b81fa18ac1e24b479446017c48f4a0d822a2832121c41d083e0734121844c9683107421181c4967f107420f87c7088a1f1259dc909120a0c2443a4b398eca11143b14b35821a03f2588c047008622da08dc11b12192ba627684f7083e10841db83b5066e0afa562c41d083e))) (q (q (ReplayFast.packedGroup 6 0x119c237841d08c2108c2678aa30c2a1d4c14f8b749547008400d846708c2133c3a980d3044601e207bc4f709ca0e1407b8aa3121929d616a835514ea0f1255cc90505ce2ae451a4c598296031262bc06114693156063887285970b2c49182d91251239e023804511cd314e089890a9123032c4484c5188ce11b459280b702d20d0a5b9c93916e624a2627c773024e1e12315c0df0c5531362338461099d312e19c839e8997119c23084ca989324cc1958928961b1d540938756909319a434481270cc91e963d388490f490b9627b841d0842139415282e50709212622287a8862f107421082e3062d141e49e8925072a22f21fdc84907f5109e2838426917f22fc586838f072222da586c923072a22ea568c41d0842022418e8ad11721083e02580eb041d026e586809a85830b7c1604c3589da13dc025804f076d2e1e08e8b8681c7038c5204a1f8632287a047c049011d126620f84210931083e2118421006e30d20d6c1bd041e06b2482c2451209311e1088b80988701140db857e8437087c60c821a911b030c44648898292052c4444c19883e108c0de81ae94e73064026846708de09f45398c1989f2310a047c0390846108404780e500552f8e0bc87c8904f07040d747f7904e07c43fb482797c6306441348c19166230421988b69603311449042cd859a0b6416b892c859b2c0449c42cb859a0b2c49c4315883a108418a4c45926610cc4744857883e108c42b4c4397823106097813114811d0e23784f90e860a1a61fc16104b9133617681ca85d7050409e889c839b119c23084cd09a2245c0e682ea8397072c51a4c39883a108c61c4c3d883a107c0e682e708991ade0fd86b6987722bc0a7888a874b0a5c1c34317862e0a92160c41f08420e941604c2f883e10846174c398386066a5b4c009165518260758b6885d70bac51a438b85d20e2a21bca6b0c1210da13dc27704f6196a61bc1e5017605aa55fc365157d299e253804f00920bec533483d893a20f2579c05f00c60f2a53fc147081912ae255852717bd183e28f8a868b7b012c02783ba831b06840c6455181420294243808c869712442a842f585ea183c53f834a88af09144ee43d58922077c579855084a30fcc1b285bd07aa094431e84570aa9126616e82c08697148424c43038a1e3002059c30301660d2a51ac41f083a113222ec41908ee0bc422e49e18552278224cc499146918361b283f30c192ee617a8bb89043143c2a647c9904209b43e44c35811200aa619cac907a12156425885490a70f741f288528c030bec300462d8a2e18b2618c4a30e9930be17082be9777121c5dd442788ea109c5634aab854e21622f6c6350b922aaa2f1c5ed0bc5286650c84ae8bfb0fdc2fe473d88ea1cf2313c4050c4d175625685d4985b011c0228436951f2a3c2ca44db890a297a26bca3d09ae15642fa84db183517de2fc85f705fe281460d84db0ab130ae1798ab698531414297483d8a261552318c4030c611e363c681791079309e1f083d1143217ba269c4cf09a6120c2b843a387460d22612c4850ae2133260cc26d0fb52fde0d287d497df0bec1ae83209567008403680f88a7314e454083651565290e0ef81f1090615045218b7503fe12ec0464011802216a40954acf83c22b3a5b0c36507e218ea301cb610c062b1a10ac12704292fae3ea8bdb0f71000631580010b092c1e1df8be894bf150452f473f87c21cfa573c481160d10de28d843695bf12145fb4ad58a7a2b7a23cc47915cd068e22281a31555298e2488a028897112c5374a5389c6298251dc2e906c121662938bea8e932d4c1478bf68c030d741a145bf85fe183a244c48917dd16ee036836089bb02d450d430f958e1374187445b8a56306222cc2210431049e28c812714c6294c6028c2308b20f6c28784830a9a16ec2df83f307f21804132845a8e8f0b64315445b8e921c7422d87b08c03049c531851914a6301422c8c230a1e120c2a685bb04ca1f1a2dfc2650f7516ee1ed83ef07c20f9c0bc87bd0e361d1c3d7845b816a216222cc12714c6146451d849d08b209943d1445987c205e43d041a38c0216fa093cc2306a218f417f812709b214140d182650ec2306c3ac41a38ebe05e440e4127984a099409382610ec1049e31e85bb04ca08b428c863f0b6e08fc2e48be9021e2994221823d03422b5417f853b07c2049c1df845908b609843ae836706d204a432e8bdb01fa068c3b24c2584ca09843af4c2384ce0994130876887ab16ec17f83d4891b14442464c21894e0d125fdc4d9109d0d4e1a78352960f128c5fd41a383462c1a56ec4a715b928c61f08a308c57043c3154ad5808a010c12043d595aa0f5260fc401092930562828a64980714f460a4bb7895e0fdc601445b84a2115c22d8bb68c8b0a5c1c445bf8a0611dc214421783b612a411082168b7b16fc32285bd0bea0d941f9855508aa0f5260ec3b50a560e7a60dc3e1109d282e1f58a0a98330aec1dd44af893a0fdc2aa443d83b608620f9c52b095e10f20f5c1eb03e611ca21fc4a3087d305e0ef8226982b12d456f4b49895e2d2221dc4a30a56112c21d4aef8a82097427c8ba48c3714ac22589de82bf057c5774611809601240b5445994c6116431f84530c35113e24f86111432113a609c0950271116629c85550c7e116431e4247883211dc1234c1188d6) (ReplayFast.packedGroup 6 0x108c20e861500a2041426488f2820b000c146841f08662e0c3c685cd11b203de0018035083a107c0c084250ae604a4431405b810e012401b8a4101b2080402d407f851a0aaa02dc02f017e233c0a480310176084448e403181f6015402c800306520cec19c8507124a03f414685a10ba20aaa017c0cb111a315447d8087040223fa001c90500060ddc557400f81962422001c905000630f4485890500fe000c173841d08420a9418e837d16a2000c221800f084e241403f8315083a046c3e2400f920a01fc18a841d0842000c1738b6302361f2a004c0cf188d000e001819b1682215c4694003920a01fc1be8003114e2d940cd800f037e241403f8315125a032c16681b9119a0024568887c8013000c482807f062a0b345b288a7125a032c0cd800f037e00c42bf85971272248c58f85ab0012050406d8b2b02fe22ec06c81471559003e004890500fe0c54001892d01960b3420e841f08420e7c16d8329054a0df4183831d16ca229c1aa887d005e05042ee867b0b050026001890500fe0c54166841f169e03dc43e8009051e0eac1be88bb01b62d32004c19b01ee00bc001887d120a01fc18a892d01960b340df8923001e0c1c482807f062a0df45b28b4d0afe05042c4809d00122d72007c90500fe0c545a7892d0196107421082a506fa01d45b28b4d0afe016c0a080db037216242e28b5d11762d5c004800f0ab602741c6834f059103de482807f062a000c49680cb03360b3420e842106fa0c745b28b4d054a01c416d81bf03722c545ab4003920a01fc18a82b1000610540cd890500fe0c5416680f7037e044c20e8421020a00c42bf805b0b12165c2e28107054a01c408b81b916ae06bc58a887a835f248459580db001e22e41578b2d1601041e482807f062a1054183831d055a21ea082c003120a01fc18a837d1699000e0cd890500fe0c5416680f7037e06bc089841d0842000c18382a506fa01d41658105005e160c2c285ab071a0b94451886911360e3c454855b05d605fc0a3810685cb06fc089802f14ee161403a81b9071a0b9459f814110f20e4c1c7886b0ab62202172c86d05d62cfa082c07f120a0c54166819b01ee108420e8003060e0df416582e5054a01d403881bf02262b445c680a1004201ec19280310372160c2c288c91116163c1c68393170a22bc0a38104864b228c44e8887065631642c985d306b10b960df8113120a0c5408b88a500621612165c905062a22445c68b5a8007241403f8315056201fc4828315059a066c0d780f7000606fc08982cb05ca00bc02d85d3062a0df41ad88a4862f033c54242e5920a0c541be831d114a228c1958b8d110d0b2e03f8905062a0b340cd80f7037e044c018805b0ba616141ad8116855b05045b4809c806704f45c7402f806600bc22441bf90ae239a001c113120a0c5401e841d037e0b2c08b83550bba174c2cc85e7078e0c5c001837d114600c4428805b119201045888609111d000e2e78b1f00060ab422286f6822f0e340898905062a2484023838f072624c445c81170ab6232c0dc837d114906e609d81b88597241418a82b1817e22445ad8087172106fe08983c50bca172c0df80cb1122248447d82b1035a31120dfc3c50bd229d4519892081ef241403f8315083a107c210839f05b60a3c19482a5071a0df4183831d01ee2d6c0df40f780fe241420e842105b60a9418e837d062a2d3c20a8b4d01ee21ea0dfc113078a29d42ef887b114a00bc0a0867b00b506be089890500fe0c5420e841f084224cc5aa80cb035e0e7c16d828f06520a941c6830714e906be089890500fe0c545aa81af110606fc49980cb059a24a4023802f0b0616ac0bf81470afe165c0cd837d0b0a22ac1c68b731656045c06c8104835f24a4023890500fe0c5449980cb16aa044c166837d115600c42c2857f16e6165c107885111a1066e482807f033606bc6298315059a1074210837d1216242443a88a1082a032c18e8031054a0b6c48380470b0a15fc1c98597116a214410788c4837303745ae419b88de1074230841f084606cc48981b9036e235c4728a2b033506be0d78912837f24140a0837d115506be03f8905035e05041be88a0835f2d64485890500fe0c5408dc415121103de482841f051e0eac06d88b880ff01fc27b84e5070a03dc09e88cf144a243207bc0f710fd01fe08d807f0986250203fc8ff183203dc0df887f183206bc089841d0842241408d82e3054a0c1c27b84e5070a107c01780c705ca2ba414782cb11ce15fc2c4809d173601fc44a808f119d0b96063802f0226241401e80e300f602742c4893f11da0b6462141bf883a108c0d9819d11a506be0d78905187a242a0d7c4f709ca241408d82e3070a107421082a5060e03dc43e80c7037e1624172802f127206bc16588eb1696310a0dfc09d173601fc449808f119906be08d80f710fa0b9449c8923083a108448282e3054a0c1c0d78893035a23f20d7c0c7005e107c2118b9b0b1606bc0d981bf18a62c7a172c41d0842241417182a5060e107c1cf8c4b066e0ca4449893702a62c3a08dc905083a108423080f708da0c94152807702360b92224c86f168221d207bc4f709ca03dc1c24317807e107418b8445088e191c02d4317807e107420f87030c92112402d429f827e233a071c04b01c503de55c80f7120a03e40108317007a)) (q (ReplayFast.packedGroup 6 0xef41c381058a1e1b0207ec05915d61b2409386c481ef098c3c640f380b20f8405b85130ab2078402c83e105e6026405b85030a2600e401e863f0c7a172417f8c1b07a20d8c090825f09d20e1c1de8530817f016405b83e10a262b2402c83e103f619441798c1b07a20d8c0908123024a1a5c353827d017d03c602c809908ee02dc2818513146103660fd86a8817f02d40338039007a01ac5e084e9070e0f2c2008170816f2f8c3434099813202fc37c4099817e05e433f403b87d620f201bc0590aa602dc2b880b700760c34033803d00d2026401b8707049626fa01bc03703f609cc357403780b2036401d830d006e03c40fd82730d5903c628080590a2603c423a8a3081e3016436c8107148d00de01b803d15bd036601b803d15be02dc386803b061a0364382409980b202dc01d830d006e00f40fd8adf01321c1438680d98db611d452386f2813300ec18680b7006e00f456f80d9013203c43788a470db103c601d830d013214042a2860300b618bc502883d0d52064435e40d98dfa1c1c35a86dd07d620f4320860508f21b0205bc067007200f4035850f01e1016605b80590a1e036202cc0b700b21b4407980d981b21c3a079c067007200f403580f187ae0e0c59b838880b302dc35b806700d203c438786c304920162078c0b701b31b0c05b82770d6d02fe01d803d0a22046a05bc0bf016e03645bd80f681b3019c01c803d00d6036205bc067007200ec01e806b01e603c407e836b07960e0c05b86e90db61bcc5b085f50c6e2b1c382830d07b102de07980f10a0203f41b584ef017e00ec05b86d70da61b541ee8a550d9a0c3408240b781fa13bc05f811507b62fb405b869e822b03cc078850101fa0dac01d81150dbe1bbc08b8a55061a1b3a08ac0f301e2045407e803d0a0213bc05f803b020a046e240843081fb045407980f1017e019c01c803d00d60e1c1e584b301f9045607980f1017e138c27f851101fa12cc5f683db022e041437486db0e0a045437941178dbe1bbc36b86f9022b0d9439e410581fa2fb41ed84b3020a1bc436c86e309aa041e0fd8098820b2b1c31a85c9020a1d04369410588ea07ec13986ad09aa1aaa07ec69903f609dc34b40f3817e03cc07bc69f02f2192a079c50f00ce00e401e806b09660a0c1e5838709de181a078c0bf002e01ac35186fd0dba1c3425982bd0dda0efc28b86f516c217c42e185c9072e0aa43858859088614ca06cc4e309de14a41e58386817f05dc0ba8678816f0f7c1f6869c813311d423e86b0811f140432a4059806e00ec02c87090d26064404c895c80b7016c37783eb0da9016e1f083f70dad0166286848880af0134024847108d2087a02ac12f046a2f02028c1ed158500c6287879104de1d5a017c31907b1003e27684f7076e0b74574400b80b202fc00180c7018600bc0058b5b10ce131c0d6888310e200c443c828d0866003c435805710da037c0a4805100aa0abc2d18b3480ab00c443c8003052e11b41ca8393110221f419d82e906f2082a028c00b018e003c435805916b6030c433802f035a21c42638883006221e4219805710da05240288003051a012405f886900aa0e4c43e82e9026e21d202bc003006221e4146808f176621a44408151072a01565cc810a801f031c005802f16b6131c44180c310ce06b4438803110f210cc02880490c12003a028c003083a107c01d80510e01003e00580c7005e030c43381ad10e22d6c2638883006221e42198049000613b427b841d083e21b40078039022a21dc108816316da05941d88881071605340e187f100a31094437400f818e002c01780c310ce2d6c05f886d10d204ec007802110ee08440b18165155a220458588f1029a1c4a007c11710ed002e065800b0006108c017841d0c2a236c00784251266224404380bf09da11bc27c891b042213145c080b70176189c12e8b08801f032c005891b005e003c0e480cb0846107430a800b11b622440d688e90302012401b80871482036402a8057017e13dc27c8211022e2be45c080b718a222e407881e7028e05a4516819312620b7c2d6892d0b3a0e4407e400f801e002e01780c30016132444c400b801600c619c80f2801700bc0058bab00922ecc1078037010e290406c84c700a222f449e81510061014627684f7041e0eec0178049024200dc0438a41035a02fc53480bb025e2fb43fb805111da24fc219892480a3108c017841d0c2a000c14b841f0f1a237420e841f1066217c431851f045a0942005c049006e021c520802f035a131c211841d0c2a014405f84f900b6041405d82030422185c08380f301ee002c46c40f781b2000c20f88af116222cc45b88c103020a340d3878d01ee16c2079c41f08420872005c003020e109404380bf020a02ec0178a69009200dc52081ad09da107420f80e3151204045f684990fee2d7c00588a9113e03cc451400b810e29a427680bf01762fb43fb8003084a051c0248037148203640d68239001503ce426843310c5002e02a8057083a03cc2ca859b0b4a16bc0da8195118623bc005884d0259041e01784c7020d041601784c7020a041e2648946820b00bc043805b017e04144578117118d0416017808700b602fc0838105022f058c10880b6820f080445e4105805e0ca419c84f908de097c08284c9125504160248037010e290406c802f035a) (ReplayFast.packedGroup 6 0xd5413143718e5609c43f9436d827e26e21b1c3631306053c4d24363829605244bd435b86460f621acc2fb0c710cbe09f832e86ab099413a82710ff50c86230846d06410c9e230846d064d0cee023873704d61da2164c74f036a0b2210dc46f043508e611c89ba8673312444b433792a605044c842eb85d621a409d886c865f05144ac41f588c211bc0ff41ed83da07d4239432588c211bc0fe431588c62b5a188c45f18210c2e0a28143129d05ce140817285bf0b7c1614185830a067a071c0e3005506e65c985110339044608881b88603000c0fb88731202083c46a42fd85f60d1206cc4e501b106ee0dd848d04190106021804085cf054c4b842b7935205344cf40db8222036a020c045008225ca0dec04d037a01e20adc15b076d0ac615882b68207040c50d40c7818e032c061894881b704344c740ad85b2036a04dc09b01590b962428bee843f0f9c1ee87c2843b087c10e410b8216167c58d42db85be2c62166c5630ae10316230846d064501fe19580c5166201fa165c2391379056e0ad83b0859329b401542bd828a252a131c72b0eae098c39342b79342053c4bf42b1829605244bb42ad829605240a6897885570aac3ef81790e250aae0bb81750ec100161678004854b0d3c1ef84170bf617e42e482ff17f614c214cc2b718610a561f087ae85070d945538b6084f704b404c427981fa28fa13bc5090c6509a632c84b109da293a12fc36b07920e1a128c0e515e107be0f7822d830a0662089c46d08ce0d12011c11314f1008601180208417154c105822d1009092e3d883f30f75082e10583e107ce1ffa105c80707ba200a102c20b040a1fbc42e83f510c109264f6841513d100860108236845b0fcc400421f843e0f841f38816843f20741f98818843b209440f83dd1035081610283fd0fcd08161fc82048423149429c420f83d210940e1420b84160fbc1f483e310b5082e10587eb07ba1f92105c3e707c21f820fdc51f0479073e42581ce83a7268c0a78980839f0fec42a8860838720240bc8732837f13f41c08297000506d611a812f04b106be24d8c08835b05144af41ab828a25920d3ca4b0355066e1798c26832b0234188419384ba2cbc27c82350249064622a8453157906060bf83e1079d05fe1f08643158217bc0bc877c82cb161c2c641378a7a128c52c40f78a1e0e1a071c0f70529004e00980e2825b004c539412980263102092c01315b9048e0098bf28237004c5e44117802604da08ac01309f5041e0098a14820b004c1b9410380260c0207ec01305f903de009836c81e7004c30f402b802600aa03cc01300f103c62528be481b313dc3228002801b003431040bf802613d411a823303be2b7205bc4190a1608ac30c40b396f21532055c3e109ad027628c823e806f100401b40998a822b3a00bc50d002d01fe163807e8103030c055406b8a0a2fc2034c0950c49019e29185b880cb14ac2ea4017981a2bb2006c5050b01001e2828ae4800b0c24003858b013a0014006801680670c24019404784ea011a02dc6910cda2b6434440598a562f7a029c22116a5011e13782730e4d00f61548396807302d425a827d156900de00984b50a560aec22084dd016606a4180837102020eea019c0c70065005e01a8309059e1702009c04704de004c34681790df9004e24188210ade004a00ac5170a71004e009869302f21bfa009c0150026019c032806900d609c432d401584d6004e00a8053090600dc0098b6f03be005c35d4013802a004c0298039007a1a943598513180a18fc2e48a07077a1abc1df80f30d5500de130803680a71ad42438b6f03be1b0413086ca808f197c0bc86be806f099432f40138026019c032806900d6195c0bc86b8802b00dc02380150d49011e033806500d201ac13d403784ce121c5b781df04de1aea016c1a50c1d005e1368666802b09e43284013802600dc33581790d9d004e009801502f219d200ac6ef0027026423b80b70a0601642898419006e14dc009801705e600b400a83bd008e016c18286d7093a20f452486410c7e1bf425484830bd6172429e81cf0a5a11cc222841f0df5011e033806b013202dc016801507960ef423b850300b2144c023852d0c52181421481fb0d5e064435f40478886111457586fa802b140c02c8039007a011c36b805308f62afc36f836b070e138c00a85ed0df5005603380150576307c081405380b200e401e82f30a261bf4287838706c60dac36f83f31679011e01c803d05e612745248ab70dfa03cc36f402d85e6026423b80b70832016429b8203005a0f8407880bf01b20ef41df83c1078603dc24e834f107a190431e85d70bb217ac17f8a1706160cbc198808118360f4409e80c70532011c05583690b1e16342ba85830b12074c02940f7807200f436e86d301e7143c54b40d9802600dc00b80bf060a016405b83e101e203dc36e80d90cde03cc13486c681e7120c0798a5f09f22a8207bca0b141e20f2079c05907c209f42fb8a0b02ee1a6a05fc0f100b20f8404c80b70a26019c01c803d00d602fc079855901ee190431f863d04fa18142e482ff18360d8c0838443088a03f41c383cb15d605dc35040fd84d60412079c0f301ef02fc02c8099016e0f8407885130ab2190431f863d0c0a172417f8c1b15020d8c0838443088a03f407b41078a0600e401e84790a5a)))) (q (q (ReplayFast.packedGroup 6 0x95c0ae81b10082031c16781ad0356043c0a2841312ce25ac4a881b70001043e0a28968819f014c00784c109760fac5d785710a7a07c40c3405380a60cbc0298091001e0fac0678a0d1331014e09482bd0122003c1f583ab019e012c07f816f02e2014c5a98b8d044a0acc087416f801e04a426084bb02de15045af818781a606520b7c129001e130425d83eb050e08843a98b5f0ae214f404640cf942605bc067816c82d70dac18a4129801e02445068a1302de0fac0b68021019f014c5a98b8d02520a1a048c00f012213041f58a030ae1024612281b9030e0eac00783eb01222f442008317098a15c42a3853d098212ec1bc8a2301ca0dac1a8837d00e6017c03680cf044e086c60981310e9e2a8452f802b09e20a4c0ad40cf8a7a2bec609874f1726290a048c1b9057a28341d583eb001e15c429e81b9030e100426084bb02d6033c1f6826517762bec04841b9801e10b41f181b9001e0eac2008053030e05ac506818a80a7014c59241b9801e12ec1f5857107ae14f40698bcd03e215420c3c245030e05840104187830e003c2608a030599061e00780d302c2130425d83eb059a14f40c38be10e8606560288bd2830f034c143822107ae029209ec3030ae1022e241853d0115003e2168483001e280a080c1df181d022e25c80d50329003e00782450115003e0078429144601b458a8245028a2582051c24517a1026e3a88a428117050c4ca4021827e05144a9400f827a0dc421483d90756151c00784bd096e2e340b6840100420c72014cad5144e0a1a010c53d05ee0df40f88bd300e201bc03680e701f214ac01481ef08e5003e0078429171a05b4506831c801f0eac21483d906d6151c241853d001e04045068167075a022c5af84fd0042061c051400f8756100421483d9090614f404d84b901aa28ec0078bd2813710a45c6816b07b2120c1f5809b099e119c2548287165e097427881b9063b09140a183fc8373151c29e82f706fa039c52180730371041618e848500e201bc02e8a35063e07bc295810515c104f6122813c83df07bc593410584aa04121b8ca0d06e110b61f5857088530fac58142d784da204216ac4e309ce0ed2168c491091e2efa167c2cf05a2280416989f8859f0b5416782d713f90b4616882d913f5109628f8a7b0aad011e02387f487fb04fc4c842cb8596265a1fdc13f028a2552188c1f106210fce0e38198827b04f44d643ed97c230dc12d408b95ea022c15e43eb8ade0eac5ff83e784da0f9a1b8c24502750c5650683790769099613283708623077c2488311062a11ca191c37d064501460698051063d0f9e132827510250eae0bc80b6827b04f44b0427b891e09ea047c62d011e188c22885be870f0a0432c84f115990dce1df82f98a0a2fa2094ca67094e077c527812915dd0bde0518ab30149074624d81d0858728645dc427194ca1d1c04e421d89de0e1a105ca29058506461498ba6816f02dc1fc8822825b120c41040fd8a2210b205bc0fd0ec204b407e87b10f9a087c05b418385f20bdc00840b78f761f2428283650a3a14dc05b87770456064205bc51d0aaa18f41b285370eee02dc3e283ed14f904b607e87cb0ec2142407e87cd0f6218343dd40fd81fa09b441240fd90460d44411837301fa060c1f9820b025a09b440c412d890604b452f82ef06ca0f342fa86430bde09c43fc420b84da20720c1c18307ce082c1388800841714741b2820b0c7a0bfc427881504d61ff2105c5ef180a203a0c1c21d04d6082a07ec82309060dcc07e827d030503f61368819102a203440e849f1855015e096805504fa136c3a7805701f909ee17d827a86e70dcc1a8826507560fac2fa8643108217bc414439b890a2a543a4810e837f13b40df437387360dcc3e4439b87361f221fcc48307eb15bc41043f384da08721f7c1e1182d0dce1f9812706e60fbc41643f3907220fc55f883a87df2afc41543ed87ae1eec61587968277265409d89ac87d720e441a8a1110750f9e138880487c7034c1a88b14874b139427b83a5000503160018297018906fe27284f909ee06fa1e7c46308d2133a04dc46508d6133a03ec07d01350e561ca87c8879305144b743c7828626721e2cc4f0f690f0e28987250a5d0eee03a85ba875720dc420437386e620fa1c8c4b907210e8e1ec837715bd0e6e420821510610e5e21c8396846f08dc3df4397841a10ec510437386e621921cac7cd07271ddc0938788870b0e8c1c24391897e11ca0a7c99f029e25f2163c00305a60b1c4944373824e20ba175c01b00320124025813305d60dcc32642258446089403c42e78a3e2eda157c7ad0f521e0c0938770855b172c15741d3855a074c0a882e68713037c1c4438f81d62bc21c5c38b0f9a0fe43dd438b87c60fbc3e140c98e3e1c8c38b81270e2902fe27c80be800b03240024381825e0e021c4c10d172d086e233821a826f107c09b410f894e1802000c10f0001048e2958122870b0d241cd834788da119c1a3438387060e143d683e10f410e161ef83eb0f850e0e3e687a307ee1eea19bc8490d290a5605c8b39171a2d4c17d8c028497012c0b6864c843f092c3e6821f0f71092e125821f052908de3ba81270f0d062e0a1813f1325061e0c38237031607e20e4c337027a04ec4a6411f8392047a1c0c131046600aa11cc23913290dce4448c3a86ab) (q (ReplayFast.packedGroup 6 0x9a073c4ed08ce00142b6807508de13e40fa816b123e02dc12e8284805f039423084e50a9a132c0178105122d03960468047000a13b4233846d09ee131426381cb0ad20b841d8834301c9011e09d8046811b0de403a4047811a04d404680470399023603a8379005e119c23084cf000a2d3c03a891f09da02340b580b6808f130c023407581ce01d40778b5101da07c461c811f11e2107420f87630eca1d9c3938445022d03b6073807501da132402340ed81de2c2c076407581ce01d45d78b5f08de13e412e826280eb039c20e84230c2a07c412288f100ea039c20e84230c2a09144788001055503be26683a481cf11bc20e84610212039c0fe813f0601039e084846708c2039c09f81f1021d039e084846708de11840fc8a1f099d01d620e841f0ed21d9c3b187650eaa0c3c110873a800b01d400280c5848a050a002c0c500ea09141bc814503e230e407384f91832314c0788021019e11bc13180c7055603bc002414581ce091426582cd1205045e47081e91105031606280750992031403a80d7074a0ba408b8916818b01d40108003052e05140f88c39029e031412288f116761d620a7c1f106a22f320a2c07501ce107421181450c2a011a0a2c021083a107c08f88f10ece1d8c3b284451225047e08f83a48287132448b40e780ea131426384cd08c213942a6893500421d8413787ca80eb050c03a81f101ce287c09ac8f7083a2d0418040e7989a01d609a841f083a051407380751445051609a8143028a07c423784f904ba2ddc131414583e2033a0a1c1cd059a23e209ac135027711840f88467083a0424267813b027f1074211819e826b04d4233841d08c2108c267813f033e00bc192413f88c2119c267846f083a07e409dca1f060104d61d2841d083e0bb459488f6821f00bc2674109848623da082cb4101d900160018933000a220a079c003083a250c440820f11bd03c648981b711c903be0018297083a09ac49381c281db07d4001841d128e221410788e281cf01cc51140e5839e2512069c93d082624ba05cc003052e03941bc83211515023627684f7011a004c5c4808707620d1c617408d969e13b4233846d09ee107c21083b5172a0d0c45f80b903a61f8a028c0d300a2154203fc483021101c60318c56808f000c14b846d08c20d6a013c3d909260c8a010c07f0042009c20f8461083a13e4237846704ba011c5d78b9f178e01c4037844d099d011e013846f09f201fc12b802103e20b3427c846f04ba2d1c0a188ac804f008403f8027008e02340738af50ac62bda046c047004e008404680e7863a033e1a882f6811b01fc0138b2f008e00842a0800115ea077c57b8b33051603c4205808b15aa088421e84d3072e0c6a023c047019e0234013802100fe150457a81df0ace0c7c1ec40cf804e15c4122813f13690236013802100fe15040c580e701da033c16685610abe121412c8af5011a13a40d8809e81db01fc010802701ce062c17b8af50ac60db2073c57106d9033e12289f0804f000403f8021019e039c57880ef046a09440138bab05a215040d5818709a2133c2b78547081a102c58e839902de04145df80f3085603da073c303019f000401080cf07b20c4c03f81ab147e011a067c00100fe033c1668571094a011c2438a27159a03b45c540cf8002008412883c680d30dfc073402180d2091401040a389022f0a04ac14f029605244ba4069800201a45498b51144a2dc2034c0690276033c2a4800100fe15040d58095014604ca067c12d00d304ec000807f0a820f6403482cd0ae215842428095026608d4566804680d304ec000807f00d20f642a081ad02e22a445d283a306ba0bec09a8255019e043a034c07f02760f6400085410356121403480a381ca028a09dc30300020c2c511806d00e603945c5807f027612940a2815f13aa06562a083ef098211ca0afc4a5162614fa0a2c13b094a0c2c5118a2501ca01fc2a0827f059a01a42438bd913a504ee2b883c8826b2ac40af82351541043e206840b06ba2b7c610837b074d033e53884b107fe0bec1a2856b051e065203fc26500fe07c41f3407f819e000408783e70ade04ec205838d0a7a12440d5808d052a283409a8a6306a2143c1be837904022f4c036824d01ce0a241d482b105ae275c20a89f513ee26dc03f898c821f043c1f340cf826a0004197813b06fa0f9c06783790ade103416b8145038a10541fd41c58a7a13242618333072207dc54681dd038a008209dc13516be0f9c09a800103560af4248853d0316061c1a8813b17a5033e09a80ce83732bfc045413b849a04ea09ac001026906c603680e6828b051409f8956835b10245d1840c83571294253840c832b138c10e417195be0df45ee416f894e13ac27683a916660bf42a8413d859204c401541298a262d14298407580ea1132000c2450001024620789e880030244000812c821f124441040cf827e05144ad40c7987e095a048c0c700020242063c0c7000227c2063c00106f204fc0a28823136a25b45d582488123050c4cd405386d60b7417183b109c6097a020c9cb139226b44c2807f138d003e1968b04800309141f5813d0002283406780a28003033c00083790145000606780a301220eac1f585710a7a033c029800f0982131426484bb071a051c51180e502d60df4039806d09e213b42958c1307de) (ReplayFast.packedGroup 6 0x8ac042806718621a12009c05900ae1a4402680490ade0cdc0ef801309521162009c66500ae1a4402c856f066e077c34a867d0922012c29e805d0032007c042828b093e051c1a880a10cda2dd433b81fd05e6066c55b84bb01ce048433983050802004a028c1db03f207fc109805080b3194c02f805d00c2018c135865a8097016400d80190272012402582b10c22193202cc0590c9a2f1430881210cee1a2408c86950a2604cc16186708267013401c8401010a113c33941198956100c20286850cfa19cc33880b18a42016e1df810c80b3012402581190561015e02b80490096016402d864c80b302c434a867d00ae0124025805902da1a14090851b0afa19da02dca9303a5015e099864d0a8619f41ed80b10d2a01643428a6b0c7a15e402d863f0b6e017c02e806100c60cdc3328057010a00b432d405981621a54251868900b21404339873f0ced04ce0588695009e013433e81330d0a10fc25184430d12016428086650ce62dfc57e862c826702c434a813314ce19b413b8662826702c453f4119828e2a4a058c0b10a860464024804b02e6099c33440b18a8619f408c84ab0d0a02c43398521080a19dc33882a90d120efc00541198c9a2a4c024804b023102c600d80190092012c058864d026604661588363059a074a058c01b0032051c5ff84030272004a057c523035d01e615b8151029226ca032caeb05da29440e0852b095a2f7c1b5845b023201e40a18349015e02c4032414386d6116c08c8aeb0a5612b45ef82ed14a207041af8078823b04740a28142823b101408e400d877e0f741b282f9121e00320afc405023a05141aa414f8eca1dec1b987b2828b053c13482810289053e1ec8281048a27620a2c405145e12c45fc839a8287308c0a183e70f21050e1f3826f008d04fe1d982d506d6307455d413d936a05344f9410382f204f204ac26b0e69014e393875f08fe1d62011c435182a1d92002c0050a1e2bb4398826b0ec100162b787cd000a014c2b787cd012a02dc01180850eee295c31e82ff0c7e17242db86410b660d443cb87bb05e6127c1c681470f92040c09083d309b2137c1b482710251040e3bb867d004e2cbc3988c0b03a21f1a029c56f0f9a025405b8023010a1ddc52b863d05fe18fc2e485b706a21e5c3dd82f30a3e0e340a387a307061f2417383d1148a14bc29884df05b2014a011c0950ade1f3401187c70a36040c3d1813f17c2048416187ba827f15bc1ca4103812a02dc2b787cd0cfa001401bc0b5080209f402a874f00ea0ad40814023812a02dc1c681470ade1f3433e80370f461f241a887970f760e0c1788a45004502762f986410c3902562b787c90f9a0e4c09d867d027e1eec1c5811506a21e5c3e687c9158218fc31e85b70b920bfc42784d909be0d943d88777159602745f484f101f60ef412283b5076e02541a0840c827f15bc09d850f0f9204843dd87cd0716144c60083d70f2e0bcc619413d82ea04ee3ef826d0e3904d6288802b053a028a022c0451549049620a89ea823f104c20889e4823b294c03f411789060352089c20d0879008e41e863f0b9219042ec849d0a26032c094852f05b2008a065c0c301960cc2087c84302f21e52086c2a90015027e243809e82131d9c10a8754820b2b043b34003800606e2028c00300a101a6001806881e7000c0ca4029800600a2045c003011503c600181ec81df000c1c840ed800609e204cc0030131039e00181ea81cb000c09240d98006293a06ac00314bd034e0018b22819f000c5d240c580060cf2060c003166502fe00185e08173000c1cc409f8006289a046c00309f9021e289851f0ef901f63cc876f005a1d6203ac74f027901c628a84470a5d014e04e862b17d1009e24381df004d011e133875680871c4c1378720807f0b14105403585d2014a019c0c100f900be24380be804f15040c940138092092a005c3f1050500161c987c88007004c2798005037e2bcc1c68071009e0b1c025800b009a00fc0028003006a22f44768925127e04340db828d08660ab42bb4013804e00140018035052e002c06c811d005e24fc1698033060e0c8419382e9170e035448f838d00f2233c0d98013117a010c0868a9f0711004e1c6800500060e841608013127a24940438b7d065a2252019c033018a2d9a019c005004e0364002892f005e24fc001841d083e011c069839d124a00cc1a7830910fe2e3401081130f4900ce001828d000a24bc49f82d30016119c230829b099e169c2e385db0b160d5c194832b112a0c5c5c688cf006621fa023c005125e24fc0018b59008e0c2443f80b9053d011e3e4841d083e21142228846805f0014562402789e606fc002c00500be017400c806300ea011c0f8802f06f20f2c1eb809f05d600842008a3b004d00be0028075004200ba023c005008e01d6038804f009613b427b841d083e16f457988bf0dd61b8437286e7088a2daa023c021000a107420f86910d121a04342802f0a022b1c28a8445077a17fa017cc3500e2013c025841d083e19cc34486810d0a11145b940278092013c0898071083a107c34486810d0a19c42228338800b011c01784c9008e009c0f88c3901ca023403a800509da2d3c0b580cf016e03cc5308204804f00bc02384c9011a00145a7880b005e0014023808d169e01d42b8846d083a108c11080e70c2a))) (q (q (ReplayFast.packedGroup 6 0x18fc537844b0b92110c011401780161dac10180290eb61d7c04e85fd0b6618f417f8bb90242000c029801701521c9a014c75f006a1d741b2800500161dac1f0804700860214014876907ae1d6442782ff0c7a0412014c05b0eae002c3b5875f000a0f8401a875d06ca011c28e85e30c5e150c56383d900521d8a021c00b0ed61d7c01a875d008e127c55b82f30eb20f5c0308768806b00d420082aa806b0aac02180350eca0dac03e403580161dac3aa80050ebe0f8401a82a7011201bc3ab403580161dac3aa806f00161dac3af800507c229ac31e82ff0c7e16dc3aa80ff141a03ec0a3865d0cc21d5c03a80b5146e00e41a480d7006a06f203ac51f07c202140d2824109be08c411780750301010e002800b0ed61d7c1f080430eca146c535805b0c861d5c2bd875501120a9c5da83bd082e0d341a480a7016a02140d2855c811329ac320860b086e02bc0d080390109010e15d8043176901be093836e80c32afc1b7405b80160422023c05b0a7a1da42a0804680b701843b483510ebe1d64179800500161dac030876906de144c1f0805b186604841ea8b0c80c30014005876b0ebe0184055875880c3016c253835d05f62f7417280f1052e2ec4221842706b21d8a02dc00500161dac3af83e1020a016c181876880b718f42bc800b0ed61d7c1f08ac7147a1d8c037875880170dbc02d80890eba145c2b78769000a0efc04d875b0ebe0184086800b08862aac3b2409b8132016c2b78769028a011a02dc0890eba02643aa8525000a04743ad809b010a2e84293836f0eca016c3af409b800a02243ae8099023a1d6c3aa809b0eca069417a875e8137026408e875b0942001453882810eae1d7c0eb809b0eb2099c2a58768813714ec044875d150217d422e87631686308a04cc0b700090226044861305550226252856f0ed20aac294840314b6011a011c0230ea901fe05e84a7017d003e0a6800e80fb010c24a407781720e12018c031173a1e2a038c17700090176097816100b901be245851105461d2c186822d019d003e061800e80d3022452e8bbc80cf0004002cbfd0009015e09d8179002d014e00180b280970f743d0402989160262002c0050f95009e137876a804b1e14130875c802b12c406c40119796143c1eb834a8007051c287824f06a22cbc5f0807f00062bd412d81b500ae0964000846b03ca13c4042800500be2f2c043849f002a301432080110c1630b43414015810e0a64091874d07060a9c2aa86410c7e18f42ec85c905fe00543ac879b1412043a00ac3530f422a043cf40038002143c2418b2f17c200940d38015010a127c0968483010e301432085b3041218f417f863f0b9216d42ec80051406143c03f8b2f0096000c26284bb085e03f40c78a9d05420a741bb81df004e00a412e838305de08a427889df057e014c3ba87550efa1dc43bd83d1140e14141e080cb00e2044411d4053810e301431f85c90b6e07ec11f81a501f61f441db814e800704b42418087180a18fc2db800514062cbc1a8850f0a7a014c0ef802706220974001822915ce01f4122806703f6272c0d2834f0f4d019e1228771069e272a029c245010e301431f85b70146014c1be8377047206641f9806f0366029403380410edd019e115823f139a27444b080ad132901063ba809b0e51009600a8be1028e00042418085093e04b40438c050c8216cc104800514062cbc0258351049e14f4122801103be009c521825d033a2c5c278807700de01cc11181c713be01a41b08311019a02840128b63057e03dc1e5838d00810046029801104d61cb2008cc050c7a09ac17f849f0a6e1cbc327872900ce306c008819a81370f8423f40678e5e070c179824680a71d7c1f08052802b120c287807f17c22cbc1a88015034e019c000876b048a02143e180050fb21e043ce822b11ea270428285190a7206943dc861b0fa9019e2878483165e2f840d3807f025a0d4426284c9085e2f845978001048a2a7404280050f021e740ef802704ba1eb4278834f13be2fdc4e140158a1e01fc5f08b2f025a0d4400a84c501d200043b580850f8600143ec87810f3a1f3c115850b0832019c1088bea802b143c03f812d17c22cbc1a880010ed6091404287c3000a1f643c0879d0f9e08ac28588f5002a019c13587b90faa1ce429584a30135026617d809880cb019410240b782ee005a00dc1750035027e0cb802a811f09843c7401183aa07641b38369002101d60c183cc80cb000410f4063894a027a021c2bb00c9005e02180630e461c4c09d801704c21c5c0478711016604841a8871500ea1c62059c28b15e9005e00b80630191005e0478711002e02ca045c49115c60a5410c4017943a0784254811704422eec00b808b052a065c1e78ae7104e10f2059c08f0e2212a408b822117760c6c14a8112811f09ac389407583361c6a031c3f900850186280808e806f2a045548a088027004c01b405f802604d2013c013004d0176009807480b3004c1c0405780260b22028c01301c5013e00980ec805f004c017404d80260392025c0130229012600981068057004c015401f83422f6a00ec11f024a279a00dc0b70275004e009800100be006c00980f915260c7200cc51d180d004e02580570d2214f402f805d009e007403080630cca01642488013143a2bb4059854f0d02138c344865b00a2) (ReplayFast.packedGroup 6 0x2464002802302fa05ec0a38017010e12742aa863f0b6e172400d8039008600f4015822b084a183c003850507862c1c17c80e1036e0042018c05717ce00c4029402d803600b2014c541018200a201ac319003100c60758b8a805f1d3c5668235009d00264f9813d02a600244c5402980120402006c00d0771009e20989f2804300341408a82803709bc13a8016802700c400b400d8a52006c0068061004e149c00f80010eea1dc43bd80b10ef9003601080130a6a009c293852900520efc0178061003e011c1228017001a27ac3de87a105be2782017c275002500a6009802904ea00ba014c01304ea00d401480130a6a009c29387d100321efc00a836507ba1ea431d85f115b6005a01ac0290042004c01a81790f7e149c3e880270a520f74526879b002a124c01f89ff0f5100d60bc802f802609cc39a402980261404284836e804315942788021159a000a009c0130abe159422b4013804e004c1f483dd0052007c0254013804e149c024801f006e091401a800104561414017803b005a24440094037800200f2013c0270a52006e00d8004804f14a40138179006d009e294817704de00d43ee4023804e008a018c04d04de00c2001c003067501360018c228097000c429404980061fb2021c0030d1501060018570807b000c3eb403b80061f0201cc0030efd00de00187b68063000c3c8402f80061f4a016c0030f5500ae001868e8053000c3f4402380061f6a00cc3d90007000c0008103000500461e08bf48017037454780f4800700ac001800b00220252001c49107ea009400181210052009401187b50f7e00643ec402b804a00aa001c02500c2000c015c0170022023a014c011002d008e0308001006a00440478061006a004400080050046100c00f82810f521efc12283df13b5008e0118061006a004400080050fb21efc017817f00061ea42fa81211771008e011863100c1008e29e850f06d602342958023004b00040304023848a001400b80110fb21f443df877d07c229ac115863f0b6e07ec01681a1010a076c00287bf0fb20f8410b8221095208640458169139d007e1c3815e80230044030856f003e008c00880610ade0914130800100ce1db41df8915123201ac1b2878680470184008856f0c260004012801100c215bc00fc28115a5004e1b285170836138401e401180c2000400280110a26007c6148621140a3014042802900460e0c009821e804701840008011000a144c00f8c290c422814014824f180a021401d8505078617bc01180130ee100a60258ac0803f098422180610002004400f8497093e127404280230052015400987a7022e01bc04b800280531e3457582ae804701840008005002214140328023004a1db41df82068047019403080010022127c042849d048a001428280230eea1dcc3b8803704f61dba011c49f010a01540f0827d092e001429e820713b60efc20387b3090601340d48038803f018400080050022016400f83bf078a1ebc3b980030242066c1a8810e803f01840008011000a110c0a38505071a007c011876d00961e34560822b088a18fc21280310b6a00a45ea402380c2004402c83bd0a7a000c098850f06d6008c015808d04660122015c02300c2000c0978131071a00040088059077a051c28284f100860a9c15a802b03c601041158557084a18fc01485b50b6e08ec0c6860e8083110c00285130eea1dec1f08445086e1de40d08a3914de065c01c876f0082021202cc5050251010e2788401176a05640ab8bad04ad008e28780610006000412280050022144c1c185550c7e172450383bd004613c402c8c0100c200041c18003048a01743a28acd00c2000c0978131048a1d3c063805f008606141be82ca80bb0ecc0ac89da80b3143c1d483af073e04fc54b83d714460eec00e402386d6143c001853d011a056c1298351073e064454b8a23138a04b4039806d097603ca00fc06100020044289853d15d614ac1c185550c7e16dc2e48a07077a007c001850f06d602340ad82b900b1007e008851300c200043b6801f150d004603080010f86001429e850f00221e7417980370f720dac02e8443048a1e0410a8c150f26188c00182ff024204bc1e883db070601f43ea893b010a078401c8a37016a120c0268189098a131c03b802280bb01840008781042a1e4c001805d1362124453181df07ae2f3a02ec06100021e0410a8793000604bc098805d0faa26c40c78a6307ae1e740d187cf151a0a7404f405d80c2000410a879300061f0c00289b114c6077c1eb879d026e00dc3dc805d03762f6a02ec13106ea0a445eb805d00f901be0f98b490352046a030c1030131016e4d3815113b5014e4d7814b130d01460a5814d1311012e1f08236808f0f9402540458a822a6c06880d500fd010e23881e503c6014201ac001002d00a6000810a804727b404889f2802f002c02d875680170dbc0118017010a00a43ad875f00161dac28984af0c7e172401a87690a0212a4139872704423094221852e806b0d44011c00b0ed60dbc28980290eb2005c3af875b07ee127432e84af0c8218fc31e85d90b6e0bfc3aa80051532306c0cd80c30102136426f83c3054a08f40bd858f05b2011200bc0290eb61d7c005876b002e1da40118a490eb1008e3af80290eb6002c3b580170ed20fdc04e8a470c1611d43b1836f107a)) (q (ReplayFast.packedGroup 4 0x258c0a68487028226bc0228b21023e0012007c05702a6261a005c057141a00261ed805a8003091400383db001228340008057001600a403c400b8002015c0048a0d048a001c1ed8bbc8003000400383db001a00241228005008210444f6837913e100260088009002a09f40078163002e091406d814703be15041278487003603440628019017603bc03d800b1335006e00383db001a09140028041004e27a200bc245000e0f6c00680168033024c19a8ba8801f00540088007001209140074017808226d2007c3db001a051c1278005008226d44cd898b01ba020c09585a90b22262c4da83db02da104400789ed05b6278a00ac057002201c2004c00902ba00a2004c011048a001c1ed81e70012051c0068005070601041948027131600cc4f4896d006a27c2004c057048a001c1ed8005177a2c8400e838f020213240044011848a001c1ed85410002015c008802900d22f42008c05707b60724060805102a625f2003c025000e0044031801f002a091400c801713de158c19f8030802315040038011010a034c1228041002f00644f84011800e0ca41278203048a01044f984570516051c0b0816702d226d44d5898b01be030c041816502a9001e1228061000e0104140801100820a04252802e802300644ec400780c200b40108245122a) (ReplayFast.packedGroup 1 0x250006004c00383db000a0034000824500822772002c001048a001c02b8009000e0914000800f0a8203040058057132e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16182 : (runProg 6 (evenMask 217) (s16182,get4 s16182 0) p16182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h32 h46 h64 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5158 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1128 u94 94),Z7835,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2445,Z3776⟩,⟨⟨(R u1 Z181 1),Z6018,(R u1 Z181 1),(R u1 Z181 1)⟩,Z1595,(R u120 (R u117 Z2780 117) 120),(R Z4028 u78 78)⟩,⟨⟨Z532,(R Z6486 u24 24),Z532,Z532⟩,(R u117 Z1909 117),(R u57 Z2947 57),Z4674⟩,⟨⟨(R u1 Z814 1),Z6929,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u106 Z2183 106),Z3352,(R (R Z4812 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5400 u90 90) u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u120 Z1212 120),(R u121 (R u117 Z2550 117) 121),Z3858⟩,⟨⟨(R Z276 u78 78),(R Z6126 u28 28),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u106 Z1752 106),(R u53 Z2822 53),Z4102⟩,⟨⟨Z599,Z6630,Z599,Z599⟩,Z1971,(R u57 Z3013 57),(R Z4749 u78 78)⟩,⟨⟨Z917,(R Z7179 u31 31),Z917,Z917⟩,Z2222,Z3427,(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5571 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1367 u31 31),Z2665,Z3884⟩,⟨⟨(R u4 Z335 4),Z6226,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1815,(R u120 Z2900 120),(R Z4306 u90 90)⟩,⟨⟨(R u16 Z663 16),(R (R Z6698 u46 46) u64 64),(R u16 Z663 16),(R u16 Z663 16)⟩,Z2021,(R u121 (R u117 Z3149 117) 121),(R Z4772 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7567 u24 24) u28 28),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2259,Z3613,(R (R Z4881 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5822 u109 109) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u32 (R u30 Z1501 30) 32),(R u117 Z2738 117),(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R u1 Z402 1),Z6394,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u68 Z1854 68),(R u57 Z2929 57),(R Z4596 u112 112)⟩,⟨⟨Z747,(R (R Z6818 u24 24) u28 28),Z747,Z747⟩,(R Z2078 u112 112),Z3245,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z7715 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2404,Z3719,(R Z5021 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5172 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1154 u24 24) u31 31),(R (R Z2449 u109 109) u112 112),Z3787⟩,⟨⟨(R u65 Z206 65),Z6034,(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R Z1602 u91 91) u96 96),(R u117 Z2784 117),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z546,(R Z6510 u28 28),Z546,Z546⟩,Z1937,(R u57 Z2953 57),Z4690⟩,⟨⟨(R u65 Z851 65),(R Z6989 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u106 Z2187 106),Z3373,(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5424 u91 91) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2582,Z3862⟩,⟨⟨Z301,Z6158,Z301,Z301⟩,Z1782,(R u120 (R u117 Z2836 117) 120),Z4146⟩,⟨⟨Z619,Z6646,Z619,Z619⟩,Z1977,(R u121 Z3037 121),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z956,(R Z7245 u28 28),Z956,Z956⟩,Z2232,Z3446,(R (R Z4856 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5717 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2681,Z3954⟩,⟨⟨(R u4 Z347 4),Z6266,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1825 4),(R u120 Z2905 120),Z4386⟩,⟨⟨(R u16 Z706 16),Z6725,(R u16 Z706 16),(R u16 Z706 16)⟩,Z2028,Z3198,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7636 u24 24) u28 28),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u106 Z2270 106),Z3641,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5958,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u30 Z1508 30),(R u117 Z2744 117),(R Z3996 u78 78)⟩,⟨⟨(R u65 Z422 65),Z6426,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u68 Z1862 68),(R u121 Z2934 121),(R Z4610 u124 124)⟩,⟨⟨Z751,(R Z6836 u28 28),Z751,Z751⟩,(R u57 Z2102 57),Z3258,(R (R Z4797 u78 78) u90 90)⟩,⟨⟨(R u30 Z1093 30),(R (R Z7722 u28 28) u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2408,Z3729,(R Z5034 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5333 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1163,(R u16 Z2461 16),Z3808⟩,⟨⟨(R u65 Z213 65),Z6078,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u65 Z1692 65),(R u117 Z2788 117),(R Z4044 u78 78)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z6523 u28 28),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,Z1954,(R u121 (R u106 Z2980 106) 121),(R Z4733 u78 78)⟩,⟨⟨Z882,(R Z7057 u28 28),Z882,Z882⟩,Z2196,Z3386,(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5493 u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u57 Z1251 57),Z2611,Z3874⟩,⟨⟨Z317,Z6178,Z317,Z317⟩,Z1790,(R u117 Z2846 117),Z4166⟩,⟨⟨Z639,Z6662,Z639,Z639⟩,Z2001,(R (R Z3075 u28 28) u64 64),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R Z968 u91 91),(R (R Z7349 u28 28) u46 46),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2236,Z3500,(R (R Z4869 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5725 u109 109) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,(R Z1473 u31 31),(R u53 Z2724 53),(R Z3978 u78 78)⟩,⟨⟨(R u68 Z367 68),Z6286,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1833 4),(R u120 Z2909 120),Z4510⟩,⟨⟨(R u16 Z712 16),(R Z6753 u28 28),(R u16 Z712 16),(R u16 Z712 16)⟩,Z2041,(R Z3209 u94 94),(R Z4782 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7641 u24 24) u28 28),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2319 u46 46),Z3647,(R (R Z4895 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5978,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 (R u30 Z1514 30) 32),(R u117 Z2751 117),(R Z4008 u78 78)⟩,⟨⟨Z436,Z6442,Z436,Z436⟩,(R u53 Z1874 53),(R u121 Z2938 121),(R Z4626 u109 109)⟩,⟨⟨(R Z755 u80 80),Z6901,(R Z755 u80 80),(R Z755 u80 80)⟩,(R u121 Z2123 121),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z1114,(R (R (R Z7729 u28 28) u46 46) u64 64),Z1114,Z1114⟩,Z2412,Z3737,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5383 u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1178,(R u57 (R u53 Z2512 53) 57),Z3835⟩,⟨⟨Z248,(R Z6098 u64 64),Z248,Z248⟩,Z1718,(R u53 Z2818 53),(R Z4058 u90 90)⟩,⟨⟨(R u68 Z581 68),(R (R Z6531 u28 28) u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1965,(R u57 Z3003 57),(R Z4739 u78 78)⟩,⟨⟨(R Z911 u90 90),(R (R Z7124 u28 28) u46 46),(R Z911 u90 90),(R Z911 u90 90)⟩,Z2216,Z3415,(R Z4844 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5552 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u30 Z1305 30),Z2649,Z3880⟩,⟨⟨Z329,Z6210,Z329,Z329⟩,Z1805,(R u120 Z2893 120),(R Z4226 u112 112)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6682,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2010,(R u57 (R u53 Z3122 53) 57),(R Z4767 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z7394 u46 46) u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2240,Z3577,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5789 u109 109) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1496 u94 94),(R u53 Z2731 53),(R Z3983 u78 78)⟩,⟨⟨Z387,(R Z6366 u31 31),Z387,Z387⟩,(R u4 Z1838 4),(R u57 Z2917 57),Z4530⟩,⟨⟨Z743,(R Z6775 u46 46),Z743,Z743⟩,(R Z2055 u56 56),(R (R Z3234 u31 31) u64 64),(R (R Z4787 u78 78) u90 90)⟩,⟨⟨(R u53 Z1039 53),(R (R (R Z7701 u28 28) u31 31) u46 46),(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3684,(R (R Z4902 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6002,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u30 Z1519 30),(R u53 Z2760 53),(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z6458 u24 24) u31 31),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u53 Z1891 53),(R u121 Z2943 121),(R Z4650 u112 112)⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z6914,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,(R u106 Z2175 106),Z3331,(R (R Z4807 u78 78) u91 91)⟩,⟨⟨(R Z1124 u94 94),Z7803,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2417,Z3759,(R (R Z5095 u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5164,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,Z2446,Z3778⟩,⟨⟨(R u1 Z186 1),Z6022,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1599,(R u120 (R u117 Z2781 117) 120),(R Z4031 u78 78)⟩,⟨⟨(R Z540 u91 91),(R (R Z6498 u28 28) u31 31),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u117 Z1913 117),(R u57 Z2948 57),Z4676⟩,⟨⟨(R u65 Z840 65),(R Z6931 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u106 Z2184 106),Z3353,(R Z4815 u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5401 u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u120 Z1221 120),(R u121 (R u117 Z2551 117) 121),Z3859⟩,⟨⟨(R Z279 u78 78),Z6142,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u106 Z1755 106),(R u120 (R u117 Z2833 117) 120),Z4114⟩,⟨⟨Z603,Z6634,Z603,Z603⟩,Z1973,(R u57 Z3014 57),(R Z4750 u78 78)⟩,⟨⟨Z932,Z7185,Z932,Z932⟩,Z2223,Z3430,(R (R Z4852 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5673 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R (R Z1441 u90 90) u91 91) u96 96),Z2666,Z3885⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z6242,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,Z1816,(R u120 Z2902 120),(R Z4310 u90 90)⟩,⟨⟨(R u30 (R u16 Z664 16) 30),Z6702,(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,Z2024,Z3158,(R Z4773 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z7582 u28 28),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2261,Z3620,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5823 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u32 (R u30 Z1502 30) 32),(R u117 Z2740 117),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z6398 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1857 68),(R u121 Z2930 121),Z4598⟩,⟨⟨Z748,(R (R Z6830 u28 28) u31 31),Z748,Z748⟩,Z2083,Z3247,(R (R Z4793 u78 78) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7717 u28 28) u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2405,Z3722,(R Z5022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5176 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1158,(R (R Z2450 u109 109) u112 112),Z3789⟩,⟨⟨(R u65 Z207 65),Z6038,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1604 u91 91) u96 96),(R u117 Z2785 117),(R Z4041 u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z6514 u28 28),(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1945 u46 46),(R u57 Z2955 57),Z4702⟩,⟨⟨(R u65 Z854 65),(R (R Z6991 u28 28) u64 64),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u106 Z2188 106),Z3375,(R Z4820 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5474 u91 91) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1239 57),Z2602,Z3866⟩,⟨⟨Z302,Z6162,Z302,Z302⟩,Z1787,(R u117 Z2843 117),Z4154⟩,⟨⟨Z620,(R Z6650 u64 64),Z620,Z620⟩,Z1984,(R u121 Z3039 121),(R Z4754 u78 78)⟩,⟨⟨(R Z964 u91 91),(R (R Z7247 u28 28) u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2233,Z3471,(R Z4857 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5718 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u120 Z2693 120),(R Z3974 u78 78)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z6270,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R u4 Z1827 4),(R u120 Z2906 120),Z4414⟩,⟨⟨(R u16 Z707 16),Z6732,(R u16 Z707 16),(R u16 Z707 16)⟩,Z2029,Z3205,(R Z4778 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7637 u24 24) u28 28),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2293 u112 112) u124 124),Z3642,(R (R Z4887 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5962,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u32 (R u30 Z1511 30) 32),(R u117 Z2745 117),(R Z4002 u78 78)⟩,⟨⟨(R u65 Z424 65),Z6430,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u68 Z1863 68),(R u121 Z2935 121),(R Z4612 u124 124)⟩,⟨⟨(R Z752 u80 80),(R Z6837 u28 28),(R Z752 u80 80),(R Z752 u80 80)⟩,(R u121 (R u106 Z2112 106) 121),Z3259,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨Z1103,(R Z7724 u28 28),Z1103,Z1103⟩,Z2409,Z3732,(R Z5035 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5338 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1164,(R u16 Z2463 16),Z3823⟩,⟨⟨(R u65 Z214 65),Z6082,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u65 Z1698 65),(R u117 Z2789 117),(R Z4046 u78 78)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z6526 u28 28),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,Z1959,(R u57 Z3000 57),(R (R Z4735 u78 78) u90 90)⟩,⟨⟨Z887,(R Z7064 u46 46),Z887,Z887⟩,Z2198,Z3390,(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5494 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u121 Z1279 121),Z2623,Z3875⟩,⟨⟨Z322,Z6182,Z322,Z322⟩,Z1796,(R u117 Z2847 117),(R Z4178 u124 124)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6666,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z2005,(R (R Z3077 u28 28) u64 64),(R Z4762 u78 78)⟩,⟨⟨Z970,(R Z7350 u28 28),Z970,Z970⟩,Z2237,Z3540,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5730 u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,Z1485,(R u53 Z2726 53),(R Z3980 u78 78)⟩,⟨⟨(R u68 Z372 68),Z6350,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1834 4),(R u120 Z2910 120),Z4518⟩,⟨⟨(R u16 Z714 16),(R Z6768 u28 28),(R u16 Z714 16),(R u16 Z714 16)⟩,Z2045,Z3211,(R Z4783 u78 78)⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R Z2320 u46 46),Z3651,(R Z4896 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5982 u24 24),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 (R u30 Z1515 30) 32),(R u117 Z2752 117),(R Z4016 u78 78)⟩,⟨⟨Z461,(R Z6446 u64 64),Z461,Z461⟩,(R u53 Z1879 53),(R u121 Z2939 121),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R Z756 u80 80),Z6904,(R Z756 u80 80),(R Z756 u80 80)⟩,(R u121 Z2125 121),Z3319,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z1115,(R (R Z7731 u28 28) u64 64),Z1115,Z1115⟩,Z2413,Z3738,(R Z5074 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5389 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1179,(R u57 (R u53 Z2518 53) 57),Z3837⟩,⟨⟨Z249,Z6102,Z249,Z249⟩,(R Z1734 u42 42),(R u53 Z2819 53),Z4078⟩,⟨⟨(R u68 Z586 68),(R Z6578 u31 31),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1966,(R u57 Z3010 57),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z913,(R (R Z7127 u28 28) u64 64),Z913,Z913⟩,Z2217,Z3417,(R (R Z4846 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5559 u109 109) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1312 u28 28),Z2660,Z3881⟩,⟨⟨Z330,Z6214,Z330,Z330⟩,Z1808,(R u120 Z2894 120),(R Z4258 u90 90)⟩,⟨⟨(R u16 Z653 16),(R Z6686 u64 64),(R u16 Z653 16),(R u16 Z653 16)⟩,Z2012,(R u57 (R u53 Z3123 53) 57),(R (R Z4768 u78 78) u90 90)⟩,⟨⟨(R u68 Z999 68),(R (R Z7501 u24 24) u28 28),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2241,Z3591,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5795 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1497 u94 94),(R u53 Z2735 53),(R Z3984 u78 78)⟩,⟨⟨(R u1 Z389 1),Z6378,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1848 68),(R u57 Z2921 57),(R Z4542 u124 124)⟩,⟨⟨Z744,(R Z6778 u64 64),Z744,Z744⟩,(R Z2056 u56 56),(R (R Z3235 u31 31) u64 64),(R (R Z4788 u78 78) u90 90)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7702 u28 28) u31 31),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2401,Z3690,(R Z4903 u78 78)⟩⟩,⟨⟨⟨Z175,Z6006,Z175,Z175⟩,(R u30 Z1520 30),(R u53 Z2761 53),(R (R Z4023 u78 78) u112 112)⟩,⟨⟨Z493,(R Z6470 u24 24),Z493,Z493⟩,(R u117 Z1900 117),(R u121 Z2944 121),(R Z4654 u112 112)⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z6916 u64 64),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,(R u106 Z2179 106),Z3337,(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z1125,Z7806,Z1125,Z1125⟩,Z2418,Z3760,Z5113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5165 u109 109) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1151 u24 24) u31 31),Z2447,Z3780⟩,⟨⟨(R u1 Z192 1),(R Z6026 u64 64),(R u1 Z192 1),(R u1 Z192 1)⟩,(R (R Z1600 u91 91) u96 96),(R u120 (R u117 Z2782 117) 120),(R Z4032 u78 78)⟩,⟨⟨Z541,(R Z6502 u28 28),Z541,Z541⟩,(R Z1919 u109 109),(R u57 Z2950 57),(R Z4682 u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z6971 u24 24) u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u106 Z2185 106),Z3355,(R Z4817 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5402 u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u120 Z1224 120),Z2576,Z3860⟩,⟨⟨(R Z280 u78 78),Z6146,(R Z280 u78 78),(R Z280 u78 78)⟩,Z1761,(R u120 (R u117 Z2834 117) 120),(R Z4126 u90 90)⟩,⟨⟨Z609,(R Z6638 u46 46),Z609,Z609⟩,Z1974,(R u57 Z3015 57),(R Z4751 u78 78)⟩,⟨⟨Z935,(R Z7187 u64 64),Z935,Z935⟩,Z2224,Z3441,(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5687 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z2668,Z3886⟩,⟨⟨(R u4 Z341 4),(R Z6250 u28 28),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1817,(R u120 Z2903 120),(R Z4334 u91 91)⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R Z6706 u64 64),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,Z2026,(R (R Z3179 u46 46) u64 64),(R Z4775 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2264 u42 42),Z3633,(R (R Z4883 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5852 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 (R u30 Z1503 30) 32),(R u117 Z2741 117),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u65 Z418 65),(R Z6406 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1859 68),(R u121 Z2932 121),Z4600⟩,⟨⟨Z749,(R Z6833 u28 28),Z749,Z749⟩,(R u57 Z2095 57),Z3256,(R (R Z4794 u78 78) u90 90)⟩,⟨⟨(R u117 Z1069 117),(R Z7718 u28 28),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2406,Z3725,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5201 u90 90) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1160,(R (R Z2451 u109 109) u112 112),Z3803⟩,⟨⟨(R u65 Z208 65),(R Z6054 u24 24),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u1 Z1663 1),(R u117 Z2786 117),(R Z4042 u78 78)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z6518 u28 28) u46 46),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R Z1948 u46 46),(R u121 Z2977 121),(R Z4722 u124 124)⟩,⟨⟨Z859,(R Z7004 u31 31),Z859,Z859⟩,Z2189,Z3384,(R Z4821 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5481 u91 91) u109 109) u112 112),Z35,Z35⟩,(R u57 Z1248 57),Z2607,Z3868⟩,⟨⟨Z303,(R Z6166 u64 64),Z303,Z303⟩,Z1788,(R u117 Z2844 117),(R Z4158 u109 109)⟩,⟨⟨Z621,Z6654,Z621,Z621⟩,Z1995,(R Z3073 u64 64),(R Z4756 u78 78)⟩,⟨⟨Z966,(R (R Z7332 u24 24) u28 28),Z966,Z966⟩,Z2234,Z3488,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5719,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z2716 u124 124),(R Z3976 u78 78)⟩,⟨⟨(R u68 Z361 68),Z6274,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1828 4),(R u120 Z2907 120),Z4470⟩,⟨⟨(R u16 Z709 16),(R Z6737 u28 28),(R u16 Z709 16),(R u16 Z709 16)⟩,Z2030,(R Z3206 u94 94),(R Z4779 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7638 u24 24) u28 28),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2316 u46 46),Z3644,(R (R Z4888 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5966,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 (R u30 Z1512 30) 32),(R u117 Z2747 117),(R Z4004 u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z6434 u46 46),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u68 Z1864 68),(R u121 Z2936 121),Z4614⟩,⟨⟨(R Z753 u80 80),(R (R Z6838 u28 28) u64 64),(R Z753 u80 80),(R Z753 u80 80)⟩,(R u121 (R u106 Z2117 106) 121),Z3263,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z1105,(R (R Z7726 u28 28) u64 64),Z1105,Z1105⟩,Z2410,Z3733,(R Z5040 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5356 u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1176,(R u16 Z2472 16),Z3830⟩,⟨⟨(R u65 Z218 65),(R Z6086 u46 46),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1706,Z2806,(R Z4048 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z6529 u28 28) u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1961,(R u57 Z3001 57),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z888,(R (R Z7107 u24 24) u28 28),Z888,Z888⟩,Z2207,Z3412,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5525 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u121 Z1280 121),Z2635,Z3876⟩,⟨⟨Z327,(R Z6190 u28 28),Z327,Z327⟩,Z1802,(R u117 Z2848 117),Z4182⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z6670 u64 64),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2007,(R u57 (R u53 Z3110 53) 57),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u4 Z973 4),(R (R Z7352 u28 28) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2238,Z3566,(R (R Z4873 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5731 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1490,(R u53 Z2728 53),(R Z3981 u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z6354 u24 24),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u4 Z1836 4),(R u120 Z2911 120),(R Z4522 u109 109)⟩,⟨⟨Z716,Z6773,Z716,Z716⟩,Z2052,(R Z3232 u64 64),(R (R (R Z4784 u78 78) u90 90) u91 91)⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z7656 u24 24) u31 31) u46 46),(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2321,Z3671,(R Z4897 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5986 u28 28),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 (R u30 Z1516 30) 32),(R u53 Z2758 53),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R Z462 u42 42),(R (R Z6449 u24 24) u28 28),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u53 Z1885 53),(R u121 Z2941 121),(R Z4642 u109 109)⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z6906 u28 28),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,(R u106 Z2167 106),Z3321,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z1118,(R Z7771 u31 31),Z1118,Z1118⟩,Z2414,Z3739,(R Z5086 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,(R u121 (R u117 Z2538 117) 121),Z3840⟩,⟨⟨Z250,Z6106,Z250,Z250⟩,(R u106 Z1746 106),(R u53 Z2820 53),(R Z4090 u109 109)⟩,⟨⟨(R u68 Z587 68),(R (R Z6586 u31 31) u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1968,(R u57 Z3011 57),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R Z914 u90 90),(R (R Z7169 u46 46) u64 64),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2220,Z3422,(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5567 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1363 u28 28) u31 31),Z2661,Z3882⟩,⟨⟨Z332,(R Z6218 u46 46),Z332,Z332⟩,Z1813,(R u120 Z2896 120),(R Z4270 u90 90)⟩,⟨⟨(R u16 Z654 16),(R Z6690 u46 46),(R u16 Z654 16),(R u16 Z654 16)⟩,Z2013,(R u121 (R u117 Z3136 117) 121),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7513 u28 28) u31 31),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2242,Z3595,(R (R Z4878 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5801 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,(R Z1498 u94 94),(R u53 Z2736 53),(R (R Z3985 u78 78) u90 90)⟩,⟨⟨(R u1 Z392 1),(R Z6386 u46 46),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1851 68),(R u57 Z2926 57),Z4546⟩,⟨⟨Z745,(R Z6795 u28 28),Z745,Z745⟩,(R u120 Z2059 120),(R Z3237 u31 31),(R (R Z4790 u78 78) u90 90)⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z7704 u28 28) u31 31) u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2402,Z3691,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6010,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1593,(R u53 Z2762 53),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z515,(R Z6474 u24 24),Z515,Z515⟩,(R u117 Z1903 117),(R u121 Z2945 121),(R Z4666 u112 112)⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z6921 u28 28),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,(R u106 Z2180 106),Z3341,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R Z1126 u94 94),Z7810,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2420,Z3762,(R Z5131 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5171 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1153 u24 24) u31 31),(R (R Z2448 u109 109) u112 112),Z3784⟩,⟨⟨(R u65 Z202 65),Z6030,(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1601 u91 91) u96 96),(R u120 (R u117 Z2783 117) 120),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R Z544 u91 91),(R Z6506 u28 28),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1924,(R u57 Z2951 57),Z4686⟩,⟨⟨(R u65 Z845 65),(R (R Z6983 u28 28) u31 31),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u106 Z2186 106),Z3359,(R (R Z4818 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5417 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1229 u96 96),Z2581,Z3861⟩,⟨⟨Z281,Z6150,Z281,Z281⟩,Z1765,(R u120 (R u117 Z2835 117) 120),Z4134⟩,⟨⟨Z615,Z6642,Z615,Z615⟩,Z1975,(R u121 Z3036 121),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨Z940,(R (R Z7239 u28 28) u31 31),Z940,Z940⟩,Z2226,Z3443,(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5688 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z2675,Z3950⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z6258 u31 31),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,(R u4 Z1822 4),(R u120 Z2904 120),Z4378⟩,⟨⟨Z705,(R Z6710 u64 64),Z705,Z705⟩,Z2027,Z3196,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7635 u24 24) u28 28),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2268 u42 42),Z3635,(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5954,(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 (R u30 Z1504 30) 32),(R u117 Z2742 117),(R Z3994 u78 78)⟩,⟨⟨(R u65 Z421 65),Z6422,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u68 Z1860 68),(R u121 Z2933 121),Z4604⟩,⟨⟨Z750,(R Z6834 u28 28),Z750,Z750⟩,(R u57 Z2100 57),Z3257,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩,⟨⟨Z1076,(R Z7720 u28 28),Z1076,Z1076⟩,Z2407,Z3727,(R (R Z5029 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5215 u91 91) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1161,Z2459,Z3806⟩,⟨⟨(R u65 Z212 65),Z6074,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u65 Z1689 65),(R u117 Z2787 117),(R Z4043 u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z6521 u28 28),(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1949 u46 46),(R u121 (R u106 Z2978 106) 121),Z4730⟩,⟨⟨Z864,(R Z7042 u28 28),Z864,Z864⟩,Z2194,Z3385,(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5492 u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u57 Z1250 57),Z2608,Z3873⟩,⟨⟨Z316,Z6170,Z316,Z316⟩,Z1789,(R u117 Z2845 117),(R Z4162 u112 112)⟩,⟨⟨Z637,(R Z6658 u46 46),Z637,Z637⟩,Z1998,(R (R Z3074 u28 28) u64 64),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨(R Z967 u91 91),(R (R Z7344 u28 28) u31 31),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2235,Z3493,(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5724,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1447,(R u53 Z2721 53),(R Z3977 u78 78)⟩,⟨⟨(R u68 Z366 68),(R Z6278 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1831 4),(R u120 Z2908 120),(R Z4486 u112 112)⟩,⟨⟨(R u16 Z710 16),(R Z6744 u46 46),(R u16 Z710 16),(R u16 Z710 16)⟩,Z2032,(R Z3208 u94 94),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨Z1023,(R (R Z7640 u24 24) u28 28),Z1023,Z1023⟩,(R Z2318 u46 46),Z3645,(R Z4893 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5974,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 (R u30 Z1513 30) 32),(R u117 Z2748 117),(R Z4006 u78 78)⟩,⟨⟨(R u65 Z431 65),Z6438,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1871,(R u121 Z2937 121),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R Z754 u80 80),(R (R Z6880 u46 46) u64 64),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u121 (R u106 Z2119 106) 121),(R u120 Z3292 120),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z1108,(R (R Z7727 u28 28) u46 46),Z1108,Z1108⟩,Z2411,Z3735,(R Z5041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5382 u90 90) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,(R (R Z2475 u46 46) u64 64),Z3833⟩,⟨⟨(R u65 Z219 65),Z6094,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1712,(R u53 Z2817 53),Z4050⟩,⟨⟨(R u68 Z580 68),(R (R Z6530 u28 28) u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1963,(R u57 Z3002 57),(R Z4737 u78 78)⟩,⟨⟨Z897,(R (R Z7119 u28 28) u31 31),Z897,Z897⟩,Z2210,Z3413,(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5551 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1282 u90 90) u91 91),Z2639,Z3878⟩,⟨⟨Z328,Z6206,Z328,Z328⟩,Z1803,(R u120 Z2890 120),Z4186⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6678,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2008,(R u57 (R u53 Z3116 53) 57),(R Z4766 u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z7365 u31 31),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2239,Z3575,(R Z4874 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5737 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,(R Z1495 u94 94),(R u53 Z2729 53),(R Z3982 u78 78)⟩,⟨⟨(R u68 Z379 68),(R Z6358 u28 28),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u4 Z1837 4),(R u57 Z2914 57),(R Z4526 u112 112)⟩,⟨⟨Z742,Z6774,Z742,Z742⟩,(R Z2053 u56 56),(R (R Z3233 u31 31) u64 64),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7699 u28 28) u31 31),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2391 106),Z3675,(R (R Z4901 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5994 u31 31),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u30 Z1518 30),(R u53 Z2759 53),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u106 Z470 106),(R (R Z6450 u24 24) u28 28),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u53 Z1888 53),(R u121 Z2942 121),(R Z4649 u112 112)⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z6908 u31 31),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,(R u106 Z2173 106),Z3323,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨(R Z1123 u94 94),(R Z7777 u31 31),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2415,Z3758,(R Z5087 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5396 u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1181,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R Z275 u78 78),Z6118,(R Z275 u78 78),(R Z275 u78 78)⟩,(R u106 Z1749 106),(R u53 Z2821 53),(R Z4094 u112 112)⟩,⟨⟨(R u68 Z592 68),(R Z6614 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1970,(R u57 Z3012 57),(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z7177 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2221,Z3424,(R Z4850 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5570 u112 112),Z88,Z88⟩,(R (R Z1364 u28 28) u31 31),Z2662,Z3883⟩,⟨⟨Z334,Z6222,Z334,Z334⟩,Z1814,(R u120 Z2899 120),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R Z6694 u46 46),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,Z2018,(R u121 (R u117 Z3142 117) 121),(R Z4770 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7521 u28 28) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2248,Z3596,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5802,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1499,(R u117 Z2737 117),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u1 Z398 1),Z6390,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u68 Z1853 68),(R u57 Z2928 57),(R Z4594 u112 112)⟩,⟨⟨Z746,(R Z6807 u28 28),Z746,Z746⟩,(R u120 Z2066 120),Z3243,(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7711 u28 28) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2403,Z3696,(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6014 u46 46),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1594,(R u53 Z2763 53),(R Z4026 u78 78)⟩,⟨⟨Z526,(R (R Z6478 u24 24) u46 46),Z526,Z526⟩,(R u117 Z1907 117),Z2946,(R Z4670 u112 112)⟩,⟨⟨(R u16 Z780 16),(R Z6923 u31 31),(R u16 Z780 16),(R u16 Z780 16)⟩,(R u106 Z2181 106),Z3351,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨(R Z1127 u94 94),(R Z7827 u46 46),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2444,Z3763,(R Z5157 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16182 ok16182)
