import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s28418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 95119098552483) (lf 7600896322462261133356) (lf 95119098552483) (lf 95119098552483)) (node (lf 963883583378350274) (lf 1022401787740766228) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13282160193960214593576) (lf 6125012668180596998164) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403029131) (lf 98964972994612) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 12080332852) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022424878693253158) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 990888685379911706) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 927837185984806940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318323159184) (lf 15436054630) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307415701) (lf 127558584336488) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019664322756792) (lf 990896382632509476) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 102815008776331) (lf 7822230222052832739358) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 1035945568885227606) (lf 8523341883) (lf 8523341883)) (node (lf 122609909481630) (lf 7969885229540465754124) (lf 122609909481630) (lf 122609909481630)) (node (lf 3326245) (lf 8191246189211708604484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 94566456623148) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 1022405086678351898) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 7969714097152671875092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 95117487743115) (lf 15436128358) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812916909) (lf 98964503134260) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 124809335144496) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007267) (lf 6493992592248802672672) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 15435874332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 963872582355566650) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577667287) (lf 846758103201513484) (lf 16577667287) (lf 16577667287)) (node (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636831121435) (lf 837756400565698590) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825606689) (lf 126451354222682) (lf 3825606689) (lf 3825606689)) (node (lf 1777825) (lf 990876589946519566) (lf 1777825) (lf 1777825)) (node (lf 3277113) (lf 8560289168072744091736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3219847) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 126455514972206) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022439171539320858) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 936852086518841364) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 116557158940756) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 13691240524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 124809066807384) (lf 14027448525) (lf 14027448525)) (node (lf 8389566549) (lf 7969822190140798730272) (lf 8389566549) (lf 8389566549))) (node (node (lf 117658348617874) (lf 113255738097692) (lf 117658348617874) (lf 117658348617874)) (node (lf 3825639465) (lf 1026932873683042380) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 990876589812301836) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 8191327243009885143088) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 963857189192777758) (lf 105014166282383) (lf 105014166282383)) (node (lf 55530505183301) (lf 1022398488668962828) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 8560027918612425900046) (lf 130307766132933) (lf 130307766132933)) (lf 3227973))) (node (node (node (lf 1646725) (lf 1089564) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 963865983809404974) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1022439171941974048) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 990910675210141716) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 927828389891653660) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 14362034262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1022439174357893188) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7969885240535582031904) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 8322236444) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 1026933972255146062) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 846777894411108364) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 972885284268736580) (lf 3227925) (lf 3227925))) (node (node (lf 10805829777) (lf 7822203208151649861676) (lf 10805829777) (lf 10805829777)) (node (lf 47834058006599) (lf 1022439170599796748) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288167) (lf 8560117990604973473806) (lf 135805324288167) (lf 135805324288167)) (lf 3244369)))) (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 927836089694666796) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442498) (lf 1022418280415428628) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241481) (lf 7010456383720266088468) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 13825515598) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 12080611380) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 124809335062566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 936852086921494554) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 918833285130780700) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1032316) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 6051171644292049518604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 6789194543922755797030) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 112160789856286) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576082975) (lf 1026938370301657174) (lf 34638576082975) (lf 34638576082975)) (node (lf 14967054545) (lf 990910674673270796) (lf 14967054545) (lf 14967054545)) (node (lf 3326247) (lf 8560226106682844512324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 7600869301964008489006) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1022413882771505178) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 6493992585651732906004) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 1015815) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 1022421581366280248) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023651) (lf 990882088712699936) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 918836583665713180) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 102262903619642) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577716439) (lf 7969660049559096819724) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 936852088397889584) (lf 3293443) (lf 3293443))) (node (node (lf 52231030448159) (lf 918821193724297246) (lf 52231030448159) (lf 52231030448159)) (node (lf 1441185969377509408) (lf 8456634458) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 827491) (lf 846764700405596174) (lf 827491) (lf 827491)) (lf 3440955))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 837765195719196718) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1022408385615937568) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1044938477575929876) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 7516930055) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 125358150811726) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 127558584074344) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 882808891795603488) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 113258019799068) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 7896161339924160348238) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 6493974566855176880140) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 7969849224932702535736) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 1035914782559649822) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 1022408384273760268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 7969741115451901263886) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591))) (node (node (node (lf 1384601) (lf 8455946247) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 95665028546606) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 1022413883442593828) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 6125039693076896153626) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 86868935032860) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 14362312790) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 124809335324742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577798361) (lf 8191291205416773091360) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269787) (lf 125352782102556) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 113258154295374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 8191183108030599725068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 999913479102775376) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1130488178395004942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 7674701296663068655630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 963864886579478572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 1022424877485293588) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 8191048004439824875540) (lf 893027) (lf 893027))) (node (node (lf 24740957888523) (lf 14362001413) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532859376786243596) (lf 927840486801653812) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300559) (lf 103365904982064) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 8191210137324945391642) (lf 974931) (lf 974931))) (node (node (lf 1466515) (lf 98964502642716) (lf 1466515) (lf 1466515)) (node (lf 837768498751226002) (lf 927843783860142138) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002017000365523092) (lf 846754804666581004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208915598884980) (lf 846777896155938854) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 18143888187405) (lf 10603937822) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911243935) (lf 1035945570495938646) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826977) (lf 846758103335731214) (lf 1826977) (lf 1826977)) (node (lf 3359023) (lf 990906280519008326) (lf 3359023) (lf 3359023)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 126455515512999) (lf 810743598760230958) (lf 126455515512999) (lf 126455515512999)) (node (lf 15638077641) (lf 1022421579353014298) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 8560027921910960783380) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 112157702848517) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 12483166266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 124809335210040) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 846773497706709024) (lf 2056403) (lf 2056403))) (node (node (lf 954846693886673028) (lf 102263037575196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 102263038115898) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549287205854937160) (lf 6051225687487578062860) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3482023) (lf 1044938479454978096) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431759) (lf 8486430102297896402974) (lf 52231030431759) (lf 52231030431759)) (node (lf 14161584323) (lf 125352782200932) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7969714093854136991758) (lf 1859779) (lf 1859779)) (lf 3162431))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 7822347324439237607470) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 138001327063072) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 8191210134026410508308) (lf 8389500973) (lf 8389500973))) (node (node (lf 927828394321764490) (lf 125352782102533) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131404458762415) (lf 13825458254) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 138003474792510) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 999902482107449376) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 116555749425180) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909034) (lf 8412679181188222074958) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 990906279579484216) (lf 3162383) (lf 3162383))) (node (node (lf 14966579343) (lf 8486529181489698734110) (lf 14966579343) (lf 14966579343)) (node (lf 117111747322053) (lf 138001326899212) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 7010555459613533536270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663))) (node (node (node (lf 1138699) (lf 810742499852582956) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1035923579323858990) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 1022425978070679588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 7010483408616565243930) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 918828887084204060) (lf 11879456911) (lf 11879456911)) (node (lf 7583703057) (lf 917594) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 124809335406672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007257) (lf 6789194542823244169252) (lf 2007257) (lf 2007257))) (node (node (lf 50029725442067) (lf 8456732700) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916399665325) (lf 963886876946251860) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232641437727) (lf 120958896668684) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244321) (lf 990899682912272446) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 113261241024556) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 124807187382286) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243941) (lf 7674728318260832927758) (lf 62129454243941) (lf 62129454243941)) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 94566456442924) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 124809334915092) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 6789122476433113088020) (lf 909387) (lf 909387))) (node (node (lf 80999653353768227677749252) (lf 737287) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 8412679166894570913844) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945487) (lf 1022424879364341808) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 990910675612794906) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 14227767324) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 954865383100809274) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232641470535) (lf 6051198665889813790732) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826438225983) (lf 7674674293757002055728) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279038238836817932) (lf 10604216350) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819218590) (lf 1035953265466703962) (lf 12819218590) (lf 12819218590)) (node (lf 14832771233) (lf 8191020979543525720078) (lf 14832771233) (lf 14832771233)) (node (lf 3424565) (lf 990910679236673616) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3473779) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 116559910174766) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022431474957811738) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 7969822183543728963604) (lf 2056395) (lf 2056395))) (node (node (lf 81605370651179753903570950) (lf 113258154016773) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 13690945612) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 124807724630084) (lf 62127843418129) (lf 62127843418129)) (node (lf 1728691) (lf 990888685782564896) (lf 1728691) (lf 1728691))) (node (node (lf 14429659283) (lf 112157702848540) (lf 14429659283) (lf 14429659283)) (node (lf 9002839869819446395028) (lf 963882478899740748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854838808) (lf 846761401736445964) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3178761) (lf 8191210149419573297200) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326811) (lf 954849989938020382) (lf 122606352326811) (lf 122606352326811)) (node (lf 8338874188302428700867) (lf 126452293927014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 6789140487533087719438) (lf 64328208785445) (lf 64328208785445)) (lf 3522881))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 954858784554647598) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 1022431475360464928) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 8191246162823429537812) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 810734797835190300) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 126458065109076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1022425980218163268) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 990896382364074016) (lf 8523800663) (lf 8523800663))) (node (node (lf 1515673) (lf 117656066375708) (lf 1515673) (lf 1515673)) (node (lf 94905178124557991190806554) (lf 1026933971449757774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 8560009903114404757516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 120959031279678) (lf 3293455) (lf 3293455))) (node (node (lf 2214830105) (lf 1035914784170360862) (lf 2214830105) (lf 2214830105)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 846777894545326094) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408207))) (node (node (node (lf 1812062219) (lf 95665967710215) (lf 1812062219) (lf 1812062219)) (node (lf 12550791339) (lf 95665968250926) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 1044959919126413348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 8191075029336124031002) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 94565516541980) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 15301738596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 117112149942421) (lf 1022439175700070488) (lf 117112149942421) (lf 117112149942421)) (node (lf 1908953) (lf 990888686051000356) (lf 1908953) (lf 1908953))) (node (node (lf 50031738707979) (lf 95668115193886) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685050028) (lf 1026937271729553492) (lf 12685050028) (lf 12685050028)) (node (lf 14967038159) (lf 7969849200743446724620) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 8191327250706466537534) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 126455380754476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1022431474152505358) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 990906276760911886) (lf 62129454227529) (lf 62129454227529)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 837764094731173932) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177416278210) (lf 1022405086275698708) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15638257893) (lf 6493947549655459119124) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476770955) (lf 12483338298) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 125356405981236) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784527) (lf 1022425978204897318) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488242360368) (lf 846777895350632474) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 95665028186140) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 15436071014) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1044959923018727518) (lf 134705007206597) (lf 134705007206597)) (node (lf 1024123) (lf 8191246171619522560036) (lf 1024123) (lf 1024123))) (node (node (lf 86871821664394) (lf 810734801861902366) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228243487) (lf 117655261102166) (lf 4228243487) (lf 4228243487)) (node (lf 14967087321) (lf 990900779068473356) (lf 14967087321) (lf 14967087321)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 96218610196643) (lf 94566456721452) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399367) (lf 1130491477735243802) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 990879888884105236) (lf 1958125) (lf 1958125))) (node (node (lf 112709673787531) (lf 1089648) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 138003474677808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 6789140497428692369440) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 917532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995749) (lf 963872583160873018) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967038163) (lf 7010429357724455305228) (lf 14967038163) (lf 14967038163)) (node (lf 115457101795695841518534718) (lf 855787295105073200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52229017165851) (lf 7896125284738862252062) (lf 52229017165851) (lf 52229017165851)) (node (lf 175926021652528) (lf 126452159529050) (lf 175926021652528) (lf 175926021652528)) (node (lf 1712289) (lf 8191048001141289992206) (lf 1712289) (lf 1712289)) (lf 3309881))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 7046766629) (lf 11677859886) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1130525562596212762) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 972880883537870868) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 116557159039060) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 116562057658446) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 15235514556) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 990893083829141536) (lf 8389566517) (lf 8389566517))) (node (node (lf 14362542226) (lf 1026933971449659420) (lf 14362542226) (lf 14362542226)) (node (lf 3825639449) (lf 1035940072937799756) (lf 3825639449) (lf 3825639449)) (node (lf 1777879) (lf 8191048000041778364428) (lf 1777879) (lf 1777879)) (node (lf 3326217) (lf 999920075367235632) (lf 3326217) (lf 3326217))) (node (node (lf 10671579279) (lf 963857189998084126) (lf 10671579279) (lf 10671579279)) (node (lf 55531042086981) (lf 1022401787203895308) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644037) (lf 6789149494732342476814) (lf 134705812644037) (lf 134705812644037)) (lf 3260741))) (node (node (node (lf 1253521) (lf 112155286536199) (lf 1253521) (lf 1253521)) (node (lf 3154485291) (lf 963865985285799982) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1130525562998865952) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211023) (lf 999920073488187412) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 963857187447488540) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 125358687682646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 963886882651390098) (lf 1044959921273897028) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023657) (lf 990900780410650656) (lf 2023657) (lf 2023657))) (node (node (lf 12416458905) (lf 8456454172) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276699) (lf 1026933973194670158) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 7674674273965792755724) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 120959433932868) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 783720899202629676) (lf 88521290481808) (lf 88521290481808)) (node (lf 47834057990211) (lf 1044959917515800588) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108608413863) (lf 972880883135217678) (lf 128108608413863) (lf 128108608413863)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 954857686519414828) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 124807187431444) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 7674539170375017906196) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 13825064967) (lf 13624369291) (lf 13624369291)) (node (lf 11068262641749675245580) (lf 12080627764) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364581849158054887438) (lf 1022439172344627238) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958547) (lf 972880883940524058) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 954862082686615580) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 918836587021303866) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 6124958620587021942796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056379) (lf 846773498109362214) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236565) (lf 113260301500446) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 1026938371241181270) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827033) (lf 999920072951316492) (lf 1827033) (lf 1827033)) (node (lf 3375405) (lf 8191327254005001420868) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 95668787273890) (lf 7822230230848925761582) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270277) (lf 1022418280818081818) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 6789140490831622602772) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 1032197) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 12482986042) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 1022424879901212728) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 927843783054671900) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 102263037837370) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 990873291277369356) (lf 16577650887) (lf 16577650887)) (node (lf 3326211) (lf 972880885416919088) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870927) (lf 918821193858514974) (lf 34636696870927) (lf 34636696870927)) (node (lf 175925618933792) (lf 8456732762) (lf 175925618933792) (lf 175925618933792)) (node (lf 843875) (lf 7010483402019495477262) (lf 843875) (lf 843875)) (lf 3473723))) (node (node (node (lf 335877) (lf 3473789) (lf 335877) (lf 335877)) (node (lf 11342766245) (lf 837765196658720814) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022413883174158368) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 7674701299961603538964) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198697611) (lf 8926494810) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524477583) (lf 126457662455886) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 1022424880303865918) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 936852087324147744) (lf 2007253) (lf 2007253))) (node (node (lf 3825410069) (lf 113258154016796) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 954876379022393422) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 6789122472035066576908) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 990896383974686776) (lf 3260685) (lf 3260685))) (node (node (lf 122606218076303) (lf 86868935524382) (lf 122606218076303) (lf 122606218076303)) (node (lf 97926681115943860034904068) (lf 1022413881831981068) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 990883187016384526) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975))) (node (node (node (lf 1646745) (lf 10604290078) (lf 1646745) (lf 1646745)) (node (lf 3959775267) (lf 95665833852974) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 124807187562532) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 6493974574551758274586) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 86869740339228) (lf 5436219409) (lf 5436219409)) (node (lf 7583703087) (lf 14362329174) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610133) (lf 1022439174492110918) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577798329) (lf 990910676015448096) (lf 16577798329) (lf 16577798329))) (node (node (lf 32437673631771) (lf 126452159528988) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 113258154393678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909873183) (lf 855787292689154060) (lf 52232909873183) (lf 52232909873183)) (node (lf 3490077) (lf 120960776110168) (lf 3490077) (lf 3490077))) (node (node (lf 3422871587) (lf 810742499382820908) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821732469624815622) (lf 1022405085873045518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 990896381156114446) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 963864886713696300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 1022425976996937748) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 8559982885914686996500) (lf 893003) (lf 893003))) (node (node (lf 42333143932939) (lf 14362386518) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915728511147) (lf 927840487741177908) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945543) (lf 124807187660848) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 990899680496353306) (lf 974899) (lf 974899))) (node (node (lf 1728659) (lf 12482723868) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 927843785336537146) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 7674485122781442850828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915598884972) (lf 8560118003799113007142) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10477894764999764770828) (lf 125354929586206) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819316910) (lf 117656066588758) (lf 12819316910) (lf 12819316910)) (node (lf 14832836817) (lf 7305577264003856629774) (lf 14832836817) (lf 14832836817)) (node (lf 3408175) (lf 990910678565584966) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (node (lf 126455515504802) (lf 810743598894448686) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143177) (lf 1130507970409906202) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 846773496901402644) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 112159112429644) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 12483264570) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 1022439173552586808) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 7010555469509138186272) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 927853678659469340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 927853680941187148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 6125012663782550487052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3514795) (lf 7674701315354766327856) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844549658) (lf 927828392979054622) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 13624729795) (lf 125352782299236) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 990879888481452046) (lf 1859747) (lf 1859747)) (lf 3350935))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 927837186790375470) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1130507970812559392) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 7969876226739257507860) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190414786698) (lf 126452763590758) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 131403519221903) (lf 117661971955796) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 1022439173955239998) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 1044938478381236256) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 116556688949276) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909018) (lf 8486466157483194499150) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 7969714092754625363980) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 990910677626060856) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 1026907583976079390) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 1022421578413490188) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7305703364793423233038) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 1006739467) (lf 11543814188) (lf 1006739467) (lf 1006739467)) (node (lf 12550774955) (lf 1035923580129165358) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 1022435873675477028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 7674566195271317061658) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 954857684640038940) (lf 14026940559) (lf 14026940559)) (node (lf 91882494582086001678942224) (lf 1015898) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 1022439175163199568) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007225) (lf 846773497975144484) (lf 2007225) (lf 2007225))) (node (node (lf 50029725442059) (lf 94568603549726) (lf 50029725442059) (lf 50029725442059)) (node (lf 103916332548268) (lf 116555749474388) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418591) (lf 999902480765272076) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 990906279982137406) (lf 3277089) (lf 3277089))) (node (node (lf 8338730055520019054755) (lf 117659287601196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 138001326915598) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 8191237152325639897102) (lf 57731273498697) (lf 57731273498697)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 10846892702916925472774) (lf 1026915281496997932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 138003474448404) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 846764700808249364) (lf 909355) (lf 909355))) (node (node (lf 81000833945388945089052676) (lf 15301640197) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 963869283820683316) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967695) (lf 1022425978875985968) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 999920073890840602) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 14362001436) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 954865383906115642) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104422856248672326) (lf 6124985642184786214924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529118) (lf 7969822198936891752496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279039888305586188) (lf 10604232734) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228325425) (lf 125351842578522) (lf 4228325425) (lf 4228325425)) (node (lf 1810593) (lf 5903651735997144842254) (lf 1810593) (lf 1810593)) (node (lf 3522869) (lf 8191327260602071187536) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 117659421818926) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 1022435873004388378) (lf 5167996995) (lf 5167996995)) (node (lf 2056363) (lf 990893083023835156) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 113258154016775) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 125358016593996) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 124807858847814) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 8191147090228696973344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708441) (lf 112158508154908) (lf 14429708441) (lf 14429708441)) (node (lf 9002857884217955877012) (lf 112157702963276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205720621080) (lf 7010456379322219577356) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3211529) (lf 990899681972748336) (lf 3211529) (lf 3211529))) (node (node (lf 10805829775) (lf 954849990877544478) (lf 10805829775) (lf 10805829775)) (node (lf 1613893) (lf 8456732784) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 846766899428884494) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 954858786031042606) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531337228) (lf 1022435873407041568) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130307430383788) (lf 7969930269934786052116) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731791) (lf 10603446300) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 14227996756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 1022431477776384068) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 8191210140623480274976) (lf 7986798679) (lf 7986798679))) (node (node (lf 1777817) (lf 117656200593436) (lf 1777817) (lf 1777817)) (node (lf 105016045559987) (lf 113257214591054) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 7969732107153134878732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 999903583498125374) (lf 3326223) (lf 3326223))) (node (node (lf 2214830097) (lf 86869875228702) (lf 2214830097) (lf 2214830097)) (node (lf 8412670170696942895236) (lf 1022435872064864268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563297027211302) (lf 7305739393590442262542) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359))) (node (node (node (lf 2885902347) (lf 12080685108) (lf 2885902347) (lf 2885902347)) (node (lf 11745452171) (lf 95665968349230) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1022413883576811558) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 8560009910810986151962) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 94566321848348) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409704) (lf 15301836900) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510599237829) (lf 1044959922616074328) (lf 121510599237829) (lf 121510599237829)) (node (lf 1908921) (lf 8560081973902582349860) (lf 1908921) (lf 1908921))) (node (node (lf 85232590957989897477251090) (lf 8486285987109820284958) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1564735) (lf 1035944470984310868) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 990896381021896716) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 999920076306759742) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 11543642156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1022435872199081998) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 990910674807488526) (lf 62129454227497) (lf 62129454227497)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 837764097147093036) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575462789314) (lf 1022408384810631188) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 6789095454835348815892) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 13690830853) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 126455917625396) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534031) (lf 1022431475763118118) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577312604388730732592) (lf 990893083426488346) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 95665967710236) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1015920) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 5460875833932270125068) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 8191327236412815376420) (lf 1040507) (lf 1040507))) (node (node (lf 102265185853586) (lf 810734802801426462) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341871) (lf 117656066408534) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 7969930265536739541004) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 990906280384790596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 127004935774371) (lf 98967723868206) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 1022407285701640218) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 8191075026037589147668) (lf 1941731) (lf 1941731))) (node (node (lf 112711552835723) (lf 1015813) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 113262180548666) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 1022439173015715888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007219) (lf 7674584212968361459744) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 1015836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 963872583295090746) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 7231790286609372577804) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 882808892869345328) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121423) (lf 918821191442595870) (lf 34636831121423) (lf 34636831121423)) (node (lf 175926021652512) (lf 126452293746778) (lf 175926021652512) (lf 175926021652512)) (node (lf 999920078052524192) (lf 6125039686479826386958) (lf 999920078052524192) (lf 999920078052524192)) (lf 3359035))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 3825606697) (lf 11677958190) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 1044959918455324698) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 120958896734228) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198713999) (lf 117656670666838) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155307) (lf 117661569302606) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448465) (lf 16846127292) (lf 14027448465) (lf 14027448465)) (node (lf 7852564565) (lf 8191183119025716002848) (lf 7852564565) (lf 7852564565))) (node (node (lf 14362591384) (lf 1035941170838618140) (lf 14362591384) (lf 14362591384)) (node (lf 1405154423310975000) (lf 112158642667596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 8559982881516640485388) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 120958897029176) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 963857190132301854) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1022405085738827788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 846767998940528654) (lf 134705812644005) (lf 134705812644005)) (lf 3342661))) (node (node (node (lf 1384593) (lf 113254932381703) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 963865986091106350) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1044959918857977888) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1044956069761974292) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 86867458637852) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1022431477910601798) (lf 1744981) (lf 1744981)) (node (lf 2023641) (lf 7969930276531855818784) (lf 2023641) (lf 2023641))) (node (node (lf 14563942553) (lf 125351842578460) (lf 14563942553) (lf 14563942553)) (node (lf 102816351084699) (lf 1035941172449427534) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 7969822179145682452492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293461) (lf 972891881338503248) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 783720901484331052) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1022398488803180558) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 120958896685070) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 954857687458938924) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 138001326964756) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 7969687075554907602964) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 14227767301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532859376786292772) (lf 7896134304032744914996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465358) (lf 1044959919260631078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958515) (lf 120958896783386) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 1026919677798285340) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 7822347331036307374138) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 6493893502061884063756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756268) (lf 990888686185218086) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888236557) (lf 116558836432926) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216607263) (lf 1035945569556414550) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827025) (lf 1044956069225103372) (lf 1827025) (lf 1827025)) (node (lf 3457325) (lf 8560262135479863541828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 810743596478529582) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638012101) (lf 124807187480602) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 7231862348601457147924) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 1089662) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 125356808634426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 1022425979412856888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023603) (lf 990883188224344096) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 963872580610506780) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 8486529196882861523002) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 120958896963632) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 7896134291938117009438) (lf 52228882915343) (lf 52228882915343)) (node (lf 4765294659) (lf 1035953266943115364) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 7305631307199385174030) (lf 1876195) (lf 1876195)) (lf 3506491))) (node (node (node (lf 598021) (lf 3506557) (lf 598021) (lf 598021)) (node (lf 11879653543) (lf 918829989817319470) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1022418281220735008) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7969849205141493235732) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198828687) (lf 8456454151) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 13825343566) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 1022435875420307518) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 972880884343177248) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 1026937269984591900) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 954876379156611150) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 846764700271378444) (lf 1777865) (lf 1777865)) (node (lf 3293453) (lf 8191210153817619808312) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592731) (lf 86869740830750) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747289283) (lf 1022418279878557708) (lf 117111747289283) (lf 117111747289283)) (node (lf 8707908163813707907236) (lf 6789194530728616263694) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260743))) (node (node (node (lf 1646761) (lf 86869874556933) (lf 1646761) (lf 1646761)) (node (lf 3959775243) (lf 95665968070702) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 1022421580024102948) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 6789122479731647971354) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 86869874556956) (lf 9731956877) (lf 9731956877)) (node (lf 7583703085) (lf 15301640282) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623812) (lf 1044959921408114758) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577667257) (lf 999920074293493792) (lf 16577667257) (lf 16577667257))) (node (node (lf 50029859676187) (lf 8322416668) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224218816401005428890) (lf 8486466160781729382484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 936852085981970444) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490079) (lf 999917877149286488) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 102266124582956) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1022408384407977998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 8191210130727875624974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 3359079) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 94565516918828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 1022431474555158548) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 6125039689778361270292) (lf 892971) (lf 892971))) (node (node (lf 24740957921293) (lf 737285) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 103365905178672) (lf 131405666967751) (lf 131405666967751)) (node (lf 811091) (lf 990900780007997466) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 13690830876) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 927843786141843514) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 7969633027961332547596) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 990896382766727206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279039888305635348) (lf 126454441230366) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819316894) (lf 117656200806486) (lf 12819316894) (lf 12819316894)) (node (lf 1810649) (lf 7969660050658608447502) (lf 1810649) (lf 1810649)) (node (lf 3457327) (lf 8191327255104513048646) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1022424877887946778) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 990888684977258516) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 112159112527948) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 12483280954) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434513) (lf 1044959920468590648) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859795) (lf 7674638256163890004000) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 112156226453532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 954875277229064268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854937112) (lf 6493947545257412608012) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3547567) (lf 7969849220534656024624) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 927828393113272350) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 126452159610982) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8191075022739054264334) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 598041) (lf 3408255) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 927837189072076846) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 1022424878290599968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 990899680093700116) (lf 15906676941) (lf 15906676941))) (node (node (lf 927837191354310794) (lf 8926494832) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458746023) (lf 14227816532) (lf 131404458746023) (lf 131404458746023)) (node (lf 6107586627) (lf 1130525565012131902) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 7674701306558673305632) (lf 2023543) (lf 2023543))) (node (node (lf 1253525) (lf 117653784674332) (lf 1253525) (lf 1253525)) (node (lf 11585104751532957843482) (lf 963883578277150798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002650) (lf 990879888347234316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 999920075904106552) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1026907584915603486) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 1022424876948422668) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 7674638246268285353998) (lf 57731273252903) (lf 57731273252903)) (lf 3391821))) (node (node (node (lf 1812045835) (lf 11678031918) (lf 1812045835) (lf 1812045835)) (node (lf 11611234443) (lf 1035923580263383086) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 124809335046180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 7969714100451206758426) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 963864884028997660) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 1032282) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785989) (lf 1044959922079203408) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443580633) (lf 7231916400593078714404) (lf 16443580633) (lf 16443580633))) (node (node (lf 50031738724379) (lf 774706004842872862) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685099188) (lf 116556688998484) (lf 12685099188) (lf 12685099188)) (node (lf 69825364353055) (lf 1044938477039058956) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326241) (lf 8191291221909447508030) (lf 3326241) (lf 3326241))) (node (node (lf 1351717) (lf 11543461932) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1130507969604599822) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 7969885230639977381902) (lf 57731273498665) (lf 57731273498665)) (lf 3293529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1035922480751755308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1022439171136667668) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 7010483405318030360596) (lf 811051) (lf 811051))) (node (node (lf 81000834017446539126980612) (lf 15301910628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 963869284760207412) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 1022431476434206768) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 1044956070164627482) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 737308) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447603) (lf 954865384040333370) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 6493920523659648335884) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529086) (lf 990893084902883376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 7600896314765679738910) (lf 1302559) (lf 1302559)) (node (lf 4228325409) (lf 125352647884890) (lf 4228325409) (lf 4228325409)) (node (lf 1777873) (lf 846761401870663694) (lf 1777873) (lf 1777873)) (node (lf 3178809) (lf 999920077514719312) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 11677679662) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 124809334964250) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 8560117993903508357140) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044590043142) (lf 1026937272199315540) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169894) (lf 13691125836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540187664) (lf 124808529936464) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007157) (lf 846777895753285664) (lf 2007157) (lf 2007157))) (node (node (lf 14429708435) (lf 112158642372636) (lf 14429708435) (lf 14429708435)) (node (lf 9002857885867424645268) (lf 112158508269644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 7674539165976971395084) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 8191291214212866113584) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 963857187716382750) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150531) (lf 127558583541864) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280612) (lf 7305649321597894688782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 954858786836348974) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 124809335013408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 990906277163565076) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 837756396002066460) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 14228095060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 1022435875822960708) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 990899680899006496) (lf 2023655) (lf 2023655))) (node (node (lf 10805780629) (lf 126450683035676) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 113258019897422) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 846773496364531724) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 1044939579771912254) (lf 3178773) (lf 3178773))) (node (node (lf 10625473221738958618640) (lf 86869875327006) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 124809334849548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777095) (lf 7674674275065304383502) (lf 131407277777095) (lf 131407277777095)) (lf 3178833))) (node (node (node (lf 5033385995) (lf 1026919680013271092) (lf 5033385995) (lf 5033385995)) (node (lf 12550758563) (lf 113261777895476) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 1022418281623388198) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 6789140494130157486106) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 94566456066076) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 15301853284) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510599237781) (lf 124809469722718) (lf 121510599237781) (lf 121510599237781)) (node (lf 1777849) (lf 8560118002699601379364) (lf 1777849) (lf 1777849))) (node (node (lf 85232590957989897477251082) (lf 783713205037154334) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 116556689178708) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 990899679556829196) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 7674737355146901635140) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 11543740460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 124809334865934) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 8191327224318187470862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 918828890305691692) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865450695) (lf 1022413882368851988) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257833) (lf 846761402273316884) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403045515) (lf 13691297868) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 12080513076) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1022435873809694758) (lf 52232104501263) (lf 52232104501263)) (node (lf 974965) (lf 855787293628678170) (lf 974965) (lf 974965))) (node (node (lf 1220755) (lf 12080021532) (lf 1220755) (lf 1220755)) (node (lf 12550840499) (lf 1032304) (lf 12550840499) (lf 12550840499)) (node (lf 134704470204565) (lf 5903597691702104670220) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007707) (lf 8560289139485441769508) (lf 1007707) (lf 1007707))) (node (node (lf 102265185853578) (lf 102265185058846) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341855) (lf 117656200626262) (lf 8523341855) (lf 8523341855)) (node (lf 14967087265) (lf 990906276626694156) (lf 14967087265) (lf 14967087265)) (node (lf 3309863) (lf 8191291225207982391364) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 7527082325669036064814) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1022408385213284378) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 8560009907512451268628) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 1089660) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 116560715481146) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 1044959919931719728) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056439) (lf 7969732118148251156512) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 1032220) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 102262098313274) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 7674512144379207122956) (lf 14967038151) (lf 14967038151)) (node (lf 3195139) (lf 891816092124102704) (lf 3195139) (lf 3195139))) (node (node (lf 52229017165839) (lf 918821192918990878) (lf 52229017165839) (lf 52229017165839)) (node (lf 175926021586976) (lf 8322416730) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859683) (lf 6493974567954688507918) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 7046832169) (lf 11677974574) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1022407286104293408) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 999902481302142996) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 117656200593413) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 13825163342) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 124809469460574) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 855787294031331360) (lf 7852433461) (lf 7852433461))) (node (node (lf 14362591378) (lf 113257214492700) (lf 14362591378) (lf 14362591378)) (node (lf 12416622761) (lf 112158642765900) (lf 12416622761) (lf 12416622761)) (node (lf 1777877) (lf 6125039685380314759180) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 7674701319752812838968) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1026907583170691102) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1022407284762116108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 7305658328797149446158) (lf 128108474179749) (lf 128108474179749)) (lf 3162439))) (node (node (node (lf 1646737) (lf 8455946245) (lf 1646737) (lf 1646737)) (node (lf 3154468899) (lf 963865986225324078) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301325) (lf 1022408385884373028) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 6051252716781923729434) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 1035914782559158300) (lf 3288604689) (lf 3288604689)) (node (lf 3288719405) (lf 14362214486) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369429) (lf 1022435875957178438) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023609) (lf 990906277968871456) (lf 2023609) (lf 2023609))) (node (node (lf 14564139161) (lf 125352647884828) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 113258020077646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938719) (lf 990893082486964236) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326229) (lf 120960239239248) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 783720901618548780) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1022401787338113038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 7305766415188206534670) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 963864884297777196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 1022421578950361108) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 990876590349172756) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 14228168788) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 927840485325258804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300615) (lf 1022418282294476848) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 990896381961420826) (lf 974947) (lf 974947))) (node (node (lf 1269907) (lf 1035926877187244060) (lf 1269907) (lf 1269907)) (node (lf 12550824083) (lf 7896134307331279798330) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 6789041407241773760524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756268) (lf 8560081975002093977638) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15944730714125) (lf 117658348077086) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070832476190) (lf 1035945570361720918) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14966988961) (lf 5903624714399380570126) (lf 14966988961) (lf 14966988961)) (node (lf 3522861) (lf 1044956072983199812) (lf 3522861) (lf 3522861)))) (node (node (node (lf 873787397950750852) (lf 3457393) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126455112851618) (lf 8486313017503677579310) (lf 126455112851618) (lf 126455112851618)) (node (lf 14564335817) (lf 138001327013914) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 990882087907393556) (lf 2056431) (lf 2056431))) (node (node (lf 918828891447050372) (lf 1032199) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 126456320278586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1022435875017654328) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 6789194540624220913696) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 102260621656092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 1026922978078392378) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 8559955859918876213260) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 999902483181191216) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 927828390697353246) (lf 52231030431771) (lf 52231030431771)) (node (lf 13356277955) (lf 1035953267077333092) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 7674566188674247294990) (lf 1892579) (lf 1892579)) (lf 3522875))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 918829989951537198) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 124807187529760) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 990896381558767636) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206245908618) (lf 125351842578437) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015240155279) (lf 13825441870) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 124809335259198) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 120958896832544) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825475609) (lf 1035944469373550620) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115739) (lf 963883575995449422) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777817) (lf 7010483400919983849484) (lf 1777817) (lf 1777817)) (node (lf 3326221) (lf 990899682509619256) (lf 3326221) (lf 3326221))) (node (node (lf 12819095695) (lf 86869875048478) (lf 12819095695) (lf 12819095695)) (node (lf 125907840311491) (lf 124807187365900) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 846773496498749454) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511))) (node (node (node (lf 900812294652559492) (lf 86869874556935) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 11745468587) (lf 1026916381008625710) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 1022424878559035428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 846764701210902554) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 11543085084) (lf 10805715087) (lf 10805715087)) (node (lf 7583703081) (lf 15435874394) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 1022435876628267088) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007273) (lf 1044956070567280672) (lf 2007273) (lf 2007273))) (node (node (lf 32437539397651) (lf 8456634396) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227823600260169882) (lf 963886876812034132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 972880883000999948) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 122060556173406) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 1022413881966198798) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 7305793436785970806798) (lf 1908841) (lf 1908841)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 94566322225196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 1022435872601735188) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 6493974571253223391252) (lf 909411) (lf 909411))) (node (node (lf 42334217805837) (lf 1089626) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 954862085505450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 138001327194160) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 990906277566218266) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 13825064988) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 927843786276061242) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 990869992742436876) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975096895) (lf 846777896827027504) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1279039888305635340) (lf 10604118046) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015844126878) (lf 117656200904790) (lf 105015844126878) (lf 105015844126878)) (node (lf 1810641) (lf 990873291411587086) (lf 1810641) (lf 1810641)) (node (lf 3309873) (lf 999920076843630662) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 113261375242286) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022425977399590938) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 846777894947979284) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 112158642372613) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 138001461510206) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763))) (node (node (lf 10671562899) (lf 1026932871938015260) (lf 10671562899) (lf 10671562899)) (node (lf 9002857885867424759956) (lf 963882478765523020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 6789095450437302304780) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3383707) (lf 990896383437815856) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282395) (lf 8412670147600688250910) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161633475) (lf 126452293828710) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 8560009904213916385294) (lf 57731139018789) (lf 57731139018789)) (lf 3408193))) (node (node (node (lf 598057) (lf 3441023) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 927837189206294574) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1022425977802244128) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 990900779605344276) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 783713199668314140) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 125358553464916) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 1044959920871243838) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 7969849211738563002400) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319065) (lf 117655261069340) (lf 1319065) (lf 1319065)) (node (lf 11585104749883086422042) (lf 963883578411368526) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844702937114) (lf 8191075021639542636556) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 882809993186279486) (lf 3260687) (lf 3260687))) (node (node (lf 2214846493) (lf 1035914784036143134) (lf 2214846493) (lf 2214846493)) (node (lf 7822338331541218279556) (lf 1022425976460066828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 990888684574605326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357))) (node (node (node (lf 5033271307) (lf 95665967710213) (lf 5033271307) (lf 5033271307)) (node (lf 11745452195) (lf 95665834033198) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1022439172210409508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 990879889286758426) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 94564040146972) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 126459138850916) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330785941) (lf 124809335472216) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443449529) (lf 7969786163542802956324) (lf 16443449529) (lf 16443449529))) (node (node (lf 50031738740763) (lf 774706005782396958) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685099180) (lf 1026937270790029396) (lf 12685099180) (lf 12685099180)) (node (lf 12913288357382309134366) (lf 7674701295563557027852) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178789) (lf 990910678028714046) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1022424877082640398) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 990900779202691086) (lf 62129454243913) (lf 62129454243913)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 94566322405420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 1044959918052671508) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7674566191972782178324) (lf 614443) (lf 614443))) (node (node (lf 81000834017453136398098436) (lf 15435874309) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 98963563429940) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 1022435874480783408) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056437) (lf 6125057710773940551712) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 15301640220) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 963872580879171642) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384967) (lf 6789068428839538032652) (lf 14564384967) (lf 14564384967)) (node (lf 14093884496544902398014) (lf 8191183127821809025072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18144022454287) (lf 837756399626174494) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228259873) (lf 125352782102618) (lf 4228259873) (lf 4228259873)) (node (lf 14564335777) (lf 7010456380421731205134) (lf 14564335777) (lf 14564335777)) (node (lf 3227961) (lf 1044956074325377112) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 125356003328046) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 138003474497562) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 855787293226024980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723245044522893318) (lf 116555749425157) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91277957880799342247591950) (lf 13691224140) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716465226405969936) (lf 138002669469776) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566565) (lf 7674674284960909033504) (lf 8389566565) (lf 8389566565))) (node (node (lf 10604445842) (lf 963883575726948380) (lf 10604445842) (lf 10604445842)) (node (lf 1515577) (lf 112158642487372) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 7969687071156861091852) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 990910677089189936) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 8412679154799943008286) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 1022395190134030348) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 7969732108252646506510) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205))) (node (node (node (lf 1384581) (lf 98959536390151) (lf 1384581) (lf 1384581)) (node (lf 8560118009301034123428) (lf 954858786970566702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849541) (lf 138003474546720) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 8191291198819703324692) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 918821190502694940) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 14228111444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 124809335308356) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 7674737335355692335136) (lf 2023639) (lf 2023639))) (node (node (lf 12416393365) (lf 7516930076) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 113258154115150) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832795852) (lf 990888684440387596) (lf 14832795852) (lf 14832795852)) (node (lf 3195157) (lf 936856487249707076) (lf 3195157) (lf 3195157))) (node (node (lf 10805829785) (lf 95669054717996) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 138003474382860) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 990893082621181966) (lf 135805324288199) (lf 135805324288199)) (lf 3211601))) (node (node (node (lf 9597722763) (lf 98964972896308) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 117659824472116) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 124807187578918) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 846773497304055834) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 11677319196) (lf 14027202705) (lf 14027202705)) (node (lf 97318457376912) (lf 15435956326) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771141) (lf 138003609256030) (lf 134704738771141) (lf 134704738771141)) (node (lf 15638143161) (lf 855787294299766820) (lf 15638143161) (lf 15638143161))) (node (node (lf 102815008776339) (lf 98966650126366) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 116556689277012) (lf 4228341791) (lf 4228341791)) (node (lf 122609976598687) (lf 7674737324360576057356) (lf 122609976598687) (lf 122609976598687)) (node (lf 3309861) (lf 990900782826569796) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044227608580) (lf 11543756844) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023109831) (lf 1044959917650018318) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960348811304) (lf 999920073085534222) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p28418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15942aa48518e1e406c4284d4d9a9a3d723edc8310fb535362db8f569a73159438d47a58f4a35340c78e6e8f4b062c0c88d388e1b1c343d250c5909e1cd41d150af89d242ba861c21905b51e464298790a18307dc63550bf846e32323a3c74700b142f616382cf06dd42ee02c8747013d42e62a0852c902720c440950b78a8e143a3a8c041107e1d4405c50b58cce175a39ec83b0e7a01623bac7e503ba1ecc3ba508d897a423402c509580b242540fc50b38d7e19242d4833903ea16f43878811902220f442442c982b201ba116c2c9045942760b1909c906b211c41a869aa15f42bc09190b18fde1d7e420875ea15f105c29d4747a13e1cea0bec17d0e8d42b620284aca1570c145444837907a20dc34d50a98a76429e3aa87f190761fc2852c83f0ea1421e8529087170942962b2856f16b9428e1c08ab2a1431f7c84fc8410e8d427607d806ea13703f403750998aca15a45a8509780b207ec84ac7790e75424e1948374a11b423439e5091897e423e3f8908d90761f82845c14d0e7f016439f882721131fcc29d477b90761dea400c0f300dd059e0b3806e830f1b642b284d30aaa200440687ad10b60d5430d8722830b061c0118184a10f15a45aa5085853e0dda841c26506a91c567d686c10e29144e11f81f88a17142c3518512a1030ed41d785089fa7194438947eb907a1faa7d4c70902ea3f4a3d7c7bb0f5d206e418881a90a321443d2871d8e0a1c74349835090671c241bf81771f520d4c30f88329f530dfc7d450298c8e40a283fc6d70cce1c6a83ec0f101a141ee1f285d6a083137482050798be219fa83bc2e7074d41d6216806e8ed320fc3b450738ee6404680880588f3f20ec3cf47a390121e8a838c6610ff1408639b871a904b198438d4621904a1882422c7030db21c7a396c72d10891fee25886808e6f1c1c42888550e6e1cb442187fb2042184c389502f8e0e10f4327902e8e1b1cdc386506f819a12a2836c3d508dd1fe638384dd0ff24102835c6a50d7214323fcc7f90e361cdc343870d90861c32834c8530ff1410638385570aaa186482047218e0a1c82833c66d0e414196381865105ce1c4c831c3a71fab211442387b689bb1c0c42888550e6e1cb442187fb1fa9136e087814685fb136c26e802e85f70bf403282faa0c3193c82e505f889a112c017505d8e0a1c3440c905b8e0a1b5c333871c8bb716ac2ed50598b5e19cc1ff86e10bd9415e2228ff8a0ab094412585caa0a716bc2d9822c90471cdc4118620a0a316b43528faf1fba09442e547338e6620022a4c54900dd413e327904d8ad21c14825870d10861cdc3fc88511f85412e2b4843f0cda1c14343868b0e363f2c2a95049908e1fea823c449088e00ba7e5cfcb0ff541160158182876f022c1db8117005d410e176867e90af1e5442b50418d221c6a81fc5b10b6600ba81ec6d90ade1c6a81dc84b0faf20c43eb50398c8e12c421c809708ad40de33f9035908a211c41550339f4a20a2818c6470e6219fc3c8885310513fe632c8ff8a05f215439687fb10a21cdc421870d0d16154a816c66120571c1438e502985da1a02813c0cd04f20e4416f502584f20b7a40cd01b10a11e5641e88188e63098c17482bc8e5f16ac32e86310e3a214442b88590e6e1cbc398882910321e542ed82bd05860f7c30a80b3094a12bc340502381ee0bfa810c7070aa61a2c388471b8e0a1c6a3e9c85110a61f4a80fc26905d60af280ec7f92037214c421501990621e5280bc22b0cea08ba80ac22b0cea3f72809c0590f424046413873ea01f0ebc201433d807a092c0f6821286670ccc352833ca01b0934164822a815300e414f80a8a0171d7c0bec8410edd05ee0be801102f50436086810b0d7540261838366a00f00ec36586cd02691256211849509953b8635686b90a593b7e76f8ee1081e3b9276fc41108363b7a802c03b02be01ba2f2c5af0bca18fa801c1ed0421400636683369fff0cdc36985c307b53ff662b840f18b13fee210842308dd3fe638582730c7d3fde222863e9d3f08e411f8e9e854b00e4152846901593fd612382431d413fce127806e9fe304240974fef8212057c0974fed884e01ba7f5c29f06013fa638583949fcf0a8c7ef4fe586961b3419d4fe39fbe02ac32c82a89fc303d40f14fdf807202a23bcc8410ef13f761258fdc8003004c00081f90c9a07f27eec1ed045d3f6e1648fd8804308bc010806e9fb3093411847c7907e1f1a7ebc4c700dd3f562aa85570d161c5630987149fa70d5c419c6990ab11ea6218806e8c23184438a88430e6e1e9441983510c3a1a6a308c6110c2a1a6c1a88837107a1ea27e8c67709593f3e36f85450a593f3642987a49f971cb442a4fc987f200ba7e3c0cd05bd3f16183833a8b9316b42e44fc38e0a19b421f871b0d22154a3dcc85d074e1cd639a87b89f831c4c30a8350879f0f3c0174fbf841a3ef62d683d50ba13ede36186510e1d1e9e3828fb70e6e210c7da87a70e5a215438f87210d0e183c3874fb586a61a347da4fbb90aa3ee642387a69f6f1c143d2885106a61a4c38f4fb586aa18543874fb38e0a1fe43fd87370e5a210c42a870d0c1e1c6a7d8c751107e1f727d7c30d045d3eb638384d10aa53eae1d784210d921b2c1ed4fa98e0e05dc1aa4fa785ce19bc1c283a30e3a1ed47d2c85310a13e8e03180690601) (q (ReplayFast.packedGroup 6 0x3efa8a7c6c30e21453639e8754a287056c0a25083849e08c255ec06707b1265e4cb8abd21062c1a7f1c4d90a192af657889971fc62c148a18abd124605b474d8f6f030a0d747bd8387160d45061e68508957b15745788923157a05b421e864f0e26210c83491410aad44a62ba9128a2970e1c82d514982ae04fa8a3c20d228b195c2e85143932e2c1456d8af109a21b04491816d0e22210c8348555228315b4583513f8cee18fa89ec35d072944ee1398366a2730c1c35d4fe3932e2bc45838b05070e158489c8acd0af22b9c7f18844a273412c833913790321c4289ac273201144ce13e827f05f944c60418fdea25f080c154471589a21c5288bc6dd222d44b6229884d0ed6065a895c3ff0945439630190e4a2530e1c833512787620f5a892cfb30aa6184c30c91218e1e206438d47158d821c547d9855310aa4482891cfa50aa6448630c871aa23f009418851178c06179c2f586230cea415488b822aa23b2064387511b8cea179a88cc11f09e21c3c3f4c7e91099445e0f685caa22b0ebc200511389b21422888c2510455443e8248552a21b0f7c251510b878a1f1402c4835906a2152884c27905c5441e04380cea20b043c881c159027d440612e860ca1ff09641a550fd8e761e1c10d50fb85be0b8413b822ea1f3057c09750f784f20d9a06ac08701a9439632a90e4a1eb04340974fff8c963ffa879c20d066943c6328870e8e2b41243968714a1df15741ea84d90a7a1b3c284506d8982111432a855d20d943b604380d0a1d7130422284a29fc73f8c26e50e98c9e1c3a873c6550d9e43961ea85c8a1c7407438850d98c9e42ec85ed01d0e1d42ee26990b5887a154a859c25b0c19427621f8552a10715b4578507b821e04fa818c52d09c204fa7ffc3c30b753fae13186209fc705b449144a58c6212927e9c3af08093eb621e8fac8e5f1c143974fc3808a438a50fc045143d3f0601890ba9f6b1c0c8594fa9807e3ffa308c7030c213e9e3818fc09eaf10f47d441878e12061a38ac7030e29214e1749030908f00e47f148418e063ed241fc7051f4d20f636d907a907715a47e148398b564362418c70b217920be2d590b4904f096484e48218e0a3d5a40fc7092105144e01a8512902b1c0c7e9480f82b20d2a398c6650e61203607b8fea86ab1c241aa45bb8b5216ea090c0330241175e2d585d683f700d40fd41fd806a07f20fcc03503f10f1e01b83c6878b00dc1e243c9806e0f2204ec031013902660188098813700c404d409f8062027a092c033024902de02080b68177010405d40b9808202e205fc041017d02f602080bc843b010c10e421f8086087a10dc0430435049e0198126879700dc1e541ff806a07fa110c0430441048e019812287d301141f443eb808a0faa1f3c04507cd0fb602283ec8e3f1c1438f45d98b5617623eac8470fa9202e423880e9013214c40a47c3904e1f0a3bec8270ef91d2e413874a8fc7209c40f4757904e1d5a3e6c8270fc51f2e41387cc8f8320ec3e0476190761d823ddc83b0f951e6e3dd879a8f1f1eec3c747e9901a1fa23b6c80d0ed91dae406876a8c4320c43104805906220ba3ccc83d0f311f9e41e87e68f671ecc40547c58f661f123fbc7b30fed1f963d987e48fa31ecc3e847bf901220823cbc8090f2d1e1e40487868eff20243bf472790821c9a3d8c8410f7d1c9641f87248f0720fc4024743907e1ec23a0c83f0f051a6e41c869a80b31d0c02c473b8e82016239cc73b00b11cae39c8058803b1cac00e47298e520072393c7270039419e382906686a31c241a843598e120d621a9c70906a50d5e38483568e271c0c38947238e0a1c8a2abc7070aad156e383855a8aa71c1c2a945558e0e15522acc7070ab116f62d485bc8b7f16a42df501584964052054c0f7015141562d69054a04f19dc813503d8cda40f2804c70b2011400e12590029fdf00ec7f74ff180763fc2152c0f90549084601e821086df1c2c1b740af807202ba055c039015507ce2d981f2877316c41dc4133807604ca098c03b026104be01d812e8bdb16bc2f640ad807202b2058c039016104d601d81348b9716b42e545cf8b5a173a2f5c5af0bd517a62d785e88bcf16bc2f3420f807a083a10bc03d042d084e01e8212842b00f410a43d9807e0f621ebc03f07ad0f7601f83dc87b700fc1ed43678e160d9a1b4c70b06d10dae385836a86db1c2c1b64fb78e063eda2e6c5ad0b9917462d685d0a1ab1c0c86a4fab807e3eaa392c7250039438e0758a1f881e42324f2ca1f05d60bb44f24a1f94ee0b9c50f50e1880a16c41da86baa1bf18dc13f827d0d76437626f84e1005d436e31b90daa15f053401b90aea1b718d4046903ea1b3199c2ec50d78766100a86ac7070e0a2eaa5d6c5a90b562eb2869c6d70db22e3a868c66f0cce29ca856c027089a42b2867c4d90a1d42de36590b6a19b35ec72781911db1432e22680c9011935060c581911a81397e36584f50d75396673181911b15366672f8d99090239626c7cd9b1a0e063c6c74e939caa3a4c0c78d7c8e1b1c0c38648518e0621427e2c03b007e3f12864c6bf0c921c3e381870ea18f0e04441501b870e41723c6c8310f193f162a3850a9ebb10fc7d64e6b831e3082734c03b007a1b347e24e159cd6385c0c78d488e231c0c3884d479cd2351c0c78e1485270a4c31f4f5789a6) (ReplayFast.packedGroup 6 0x4b5e616818d179d4b5607092d380ea0262968c5ad0b664702967c155020e04c2966c46701554b2e121823d18cd4b2601b803518dd4b1e20e841919b542560f39094a58b302c0c58c2ca58703840748bd8a583141423583dc96931aa435a852d0c5a18d42518c0318b2315c62d92991692318295fc32b0c952fb6021804117d94af603f80d2a52319ec9484c7b98f6329c11c8c8c98f7091c11e8c7aa57731540c58c34a573062c95bc105215d4ad6678867b19414ace0a4926f182d2d2623f851716914ac60ab81bd03c54abe60784e919954ab60ae8134a5571fdc29d526f82aa49ba0bec17d03b94aa620787388c9716b42d9864aa54f008c05552a59856309418b8c00a54716dc62a52a18742326294fc3a1180d4a7630f8558a53716b42d9825704254a6662a84e918b54a5e24c91caa52b134c2aa44fb8b5a16c427d83daa5271efc39d5291856e0bca947c33f07454a36231928b88520f6293cc03b24f14a2663c8c1f062e32d2943c15f026925362d685af129a2542942c31718e91f1602c87c5079525364a785f112992dee2d685af16f22df42f88b7aa5072f740c88c18a50349dc380527f98ba49f665883a1194149ee12a82aa8c970954109443b989a311c18b8c02877b192c1de843b08b13f0e2408fc2a4f30424040903ea4ef16b42d7806b00d218327f5c6d11fd549d6311862b05bd49ce20883ad09d20fac29b87cb0fe549c632b85c8a4df041c097526d824a49ae3b387f70a6549a61d783daa4cf149429586baa4cb1dbc3af8120a4c7093c1175261820e05540a1525f81ee3f7a92ec30d04fa0d9a92dc15d025d44462f691110bcd49662e882570b91495e32c82aea4ab1b9c37986ba842f095410b52538b5e1b848be52518a1e11ac286517d89b245f241ec5ab1079493e80e8558a49b1c3c80e909ca49743c481a9042a12f090c84b4eb59d6a3b541cd8ebea49305640a2524787fe1b842964d398db234e2922c7af10ba40aa7dec6cf1f79490e2f8865f20854906176828ca47f1b842f350438c8e410a91ec6210d3548ee89383d7075e14b291cc42d07b148de3308381239148d63018700a4670f9481e856f10b21f6c244523185da0e8a917c5ef05ca19fa7dfc6591f7d48b61ea86550ba20cc4288522b8662142a914c1d7070e1ee481552278c861c4a912c20d0cae0aa2405c80b1055488e7d2902a8c13195423784770b9203e4305860900dd0ac615882ad040609d401752218be216ea90fc6ab0e014876819871a9fd7195c7f551658e1645928f6c11102261bd28f0d1ed07ad1bd637a91e0a43704349055219862e07e290bc143242b044c08886baa42701fc0768fdf0156472c0679211888a19dc8b64631805206ec8a444798c4618c4239447188f218a4238520f88da118431f477581d21dd425d520d861a09f41b651f9881a0eb409191f90789482e0ae8130843b175410e520981d21dc43f081dd0976067423d91ca824f03840188149024e1d8c3a590110012026a903c5d5043a0fb4902c7d10f113fde1ed83d70caa3fda901c03101ca1caa28ec5df0a3a1012900c029004a062204fc191013d47fe0c881228f2f04140c58122895713a41d683c4894b129425542f38e761e5c17951fd870a0df455a5097808600d40f39097043a1d043bb872b0bf207ea8fdc3c50f8a1d3a8c7c069231d45b632c916ca3f31f143b35097806a17dc2f89096a3ef469409886cd021946fe32191bea3eb104c39e51f380da0bfa8acc64322b147c622e84690c7d13fe0278051068913ce27984ff0d7547be23280f9004e02aa8f6c4c1080147ae2e383daa3d3045435d51e78b8a084a8f2c24b04551d3602a805300ae07e43bf87650e9a04840088098a3c71b242e551e18dd21aea8efc109026147762a18142a3b704140c78122a3b3180c1ec51d7810202aa8eac1e7043d474e03980b90136427c3a951d180e602ea8e7c4fd026147362e184ff07b5472e03f80ed01a11c767d28fcd0e39472638491c70c421eac42c871ca38f1a3c34b91c5a0563eee7dd8350a387020c07c80aa9f934374296813d1f9147061298212a37f40dc38751bd84aa084283ac03f20e946ee20d80e9211946e63498350a36f037406d8eb4a36b01e405c51b381d2037c6d351b1806600dc01a8e2ca35f106c67a51ad99ce321c2ea8cfa8c031cec3df8600a2331b0c88c48578dae416c42b882ea35709a41604fd388423f4a8d4c1e703f1469e14e8210a34b058409a51a384e60daa8d0c8190e25467e07a80b0a33b055c0a2519b8102060a8ccc0870305465e07680b0a32b047c18c519386de0c3c0a351918d8243c28b4c64b22d1463e03182fea31b10f422c518b823e13c28c3d011230d462608b84e3004e060a8c3c7f30a6d461686f8366a307193c3895181821e05028bfc08f08e545f636986baa2f7018c098517982320cfc19b51778ce61b841ff85e6a2eb187c1ac438d871a45ce3378720a2e31b04388516f84de0b7a8b6c26f0c7d45ae2688554a2d30f0c2df5167841a0cea8b2c30721be40228b1c35f0d7543ce36890f2a2c313048afc445225719cc89551178d92445a8aec07f005d29c63378a70a2b705d40c351598d861c3a8abc65105193ece3618fb3208145560aa813e9fd708342e544dd89ba1c7a338c6711fd5454e13f836aa2a317bc2f44fbf8d9e))) (q (q (ReplayFast.packedGroup 6 0x45348da46eda0221dcc0ee46eb81f24b32374c5d50441177e6498c970b871bc43729214878338cc0a6814b1e563c5c144cc93192e1bb2093c47b08fe12047978dcf03a2034203bce3300ee049c0a4814d1d624d5c795428589ca0a12093c0771c6600ac09384e50df23cac142c4e91e4a3cb4216846b07ad049e09386f91e55049e37b81031c66048c3b387f700ee00ac0938f25085a14ec29a8411083614547938f29269611948ec41279c66049c37b810302461bbc297876300ee1bac2e292ed0df6035c7198ef30046007c0148f1706660c5c48580ab05fa494203bc6ef1c66324c64b92f71aba007c03b80d701c203947588f290862055c03740779aba01dc37b81031c661bac2e2802b1926325c96d840b050a104479392151926325c35685df24ce1012142cf2b0dd2324c64b9214822b113c20585b507820f6479240778dd61bdc0938ef31c6600cc2e28103005632546488c93192e139437c8f2b029a13a427584e71e4a3cb421683db07ae170c22784631e52039420d90110e721cf47e08763213e1f8414482850242026c18a807500ee39fc08b81150d761b5491e84bf0cc612ea37bce330dee4d649ad8d5d031e4ce29adc02301ea02ac9ab8f2b09d23c942358f2ca6af10cc9ab53599d62062c99c532581f2119c8e18846a3f313a499b846b1e491bde71986f71f53043c73f818b031e3ac46ae815709351bde033840b084e10c4219842d1e4e3ca47958f25029a043c24f86f71cfd127e01985c50046324c64b810f1cfe063c6ae93030156373c2279358824f38cc01985c50046324c64b810f1cfe3ea40938eb102ae4c948fc849f031e3574796849b01ea4c0c05584672692109c6e7844f1e523c94793935981be4c4a8fcc02b1926325c27291eb26be3c9224fce33264a1bac0938eb102ae3ea42e281030046007c24f92db1e4a035c0378fed08623c9c79491f901ca113c99f53259926325c97bc14d26b51bae0149360893f049c75881571f5238cc2e281031926325c37590751e4e035c02292da824f3ea40878e7f022638cc2e280290056062c24f8f25085a47ac2e3930926b21394109844f06261b4c09392511ab9127e719810f1cfe062c0a48fa90b8a040c00f80291926325c97b849f1e5210c4037815b026e3cac274936125b6038406d93251ab94d8602280431e4e4d4c785449fa5ee3ea40878e7f1c66127c8f68f2a893f03a40c581490b8a040c01184e925b6402c0228041033a068c7938dcf093e3cba97bce33021e39fc0c581491f521714081802b00ce035c8f68f2b09d24b6c80580450082068c7938dcf1e5e149c97b51ed9926325c8f6535f89d24d6e8f68f2a9f5300ac6498c9708164d6c79386eb1e4a105c20a8f2b1e52056c28f8311098a1002375c4270046007c014802b23d6171c17e821306161b4c7d486eb0d754d760728f28a6b710442068f2b1e4a4d6621980290056171c109830b0dfe3ea29abc16509354d5614b920f01554aae9558766a6a7178c1175265a4ca07729a8c46b1aba4d3e0c79330a69b10b41ed534b884e101224fc49f01a14d260c78d5d01ea4d0e23580aaa3cf4d0c6ae45c5846a171478b815923ce0d2a9a2c01f0852426a9a1c44f268303d405545e18a2a145c0a281bf1e5d17161208ef304923cc46498c97046a00a411d8f0b045e178490a86cd0b891bde0c58eb08ddb1bb437b9214a3cf4d040898c93192e479c785823726863bca8f3c159268a3cc49a08107022208d46498c970bc2479c7f2534781ea3f7a9a2d3410226324c64b824304923bcc78b93438dba0c7a9a0c23500524d04798823d26794d066498c9726821b3490a5341820e044434e86eb066d4cfe0558d5ca3cf044c0149215063e479a99ec22f1e154cee0cf9339821e39fa99bc4e509d20f5c7925335875e10841eb533381ca114c04d533180ea026a997cf29092e373a996c629095946060da9180a65701cc994c0d901714c9e90a8140a64b484c6e75323821e050a990c07f01da02aa98fd1cb07224af298ec2571fd94c6e0838142a633020442351cf8212473a8fac04523e90c4600f806e83df07bc188432d821a04c218fc32d063e1aea98bc40f08fe12ea98ac6df0dba1012989c045075a442a988c6730bd14c3e19490f88f2f05243cb530d822e0622985c3291fdd020e04180850c7d4c262e383d8a60f120c0d380b8a3d710b48f55305890202e296dc03325b54c0e0dd921287d30eb42ea83e8a603072488348e191c223942b488eca5ff03b47ef449b807203d403744918922126c31f471d8702099438e44a187620f72169c49d094218fa163c2c705a618fa3dec40b00ce1ef4255844f01554bf60e39180a5f7041418b812085230a1c04e428b8516185414850d7884e178c86b45c58b8a0cf297cc1e70f0e1dfc0fc82e7043549ae9358122a39f05848e752f7893e100297ac23703ce07f2979c25d04aa172a978c4d90a821b2c28752ef8f96404400383e6a01707748058122a22b108424f91148f5303fc3d452ed806e105c80852eb80f202da974c2a9055e03dc05552e7980a1754609409f81c2027a972c087207d4b8e17182fea5c3036c5fc52df8cf63162965c6b50d420eec274850f129913f627e92cea58f4b1c671841519e942fe96590bf18f14b760a88149182d4b6e808876302454b66076807f019d) (ReplayFast.packedGroup 6 0x325c97d875d0ec61d9c3e3877d20221fdc0938f2f037e0f9c00d83ad03fa3c942da92cd07b6373c27291cd0a6e0514795852109e506fe022801f00ca008c23d84871b9e47340684127820e38cc01985c5008a0f0400f8fa91e16092c779824f1e2e043c73f92fb0ec6404403280230dee3ac40df81270b1e3ca20dfc1071c6600cc2e2804507821d8c80886f71d6206fc3ae87c7003e01a4032802307ce0eb479292cd1b9e03442bc8144a3b3041c719810f1cfe324c64b818f242635727d4d1d91e2e3ea46e783c1020e38cc0878e7f003e324c64b920704ae3bcc97692fb031e4d649818d5ca5db007c90382571de6079c7d48dcf00ca008c02291cd019e0acc2e2875d247b1d0410d52079f52373c00f8065004601148e680d1019e0acc23d85c51e6217541f682218f9e1e1c110500b820e38cc0878e7f031e402c6ae407789d201da8eccfa91b9e008c00f8065008a473406782b301a211ec2e2825504ba3bcc79881e7240d47361e081071c6600cc0878e7f0b8a06740dd8eb103163cb43768eb1003e019401180e901c247347944fa9820e38cc0878e7f003e01940118fa9024e121c7948f2f23b2062c91e51d9808a0f040838e33006617142c78eb12676036c3764fa9808a0f040838e33006617147d4801b07ce1f1c39580db01be47647584fa9808a0f040838e330066043c73f801f00ca171401192ed07da0f9c2ea83ad1e623c9412b825d1de63c5c96690110e761d8c3bf92fb1f52063c6ae52cd803e019401180df01b24b32976c10f1cfe01e402283c1020e38cc019801f00ca171408180230f921f1c393872b075a037c06c8f25259b3ca464a8d5c8783041c1e051e988024c442024117822e47a288ac073222948f62d18eb09f7b19547de51e7803e01b401584e9266e4ce479251cda59a357288ac0d90135402e00f80650046324c64b8fdf26aa3cb27d4c31723520a047ef47c3862e0d123dec06900ca078a37acf2b0dea3cc23b7c1e70435177e8f880aa8a3b00dc20a9010803f041c00f43eb88f610020bec17d01350f2e03c9304826f102c20e840f1e623c9c6498c97082a106c7928f2b239a147435d40778b423caa00fc5c50206008c00f8e33006601dc79883c10bbe3cac20f810f1cfe0fac09b815707963ca407e934500de3c9421184e91e4e011498992db089e063c99f43cb826e055c2ef8f2b1c660f2c2748f250ede01140208f271b9e108407783108edf008c719810f1cfe04dc2ef8f2b079613a47928f2d26920fac03b8f31083e0f0401985c500561ce484f876f00ce03d499b8d5d089e4cc23b7ce330206008c0878e7f026e177c79583cb09d23c947969349078201dc798841f0b8a0fac01990110ec604841898739213e00a49a18d5d00ea0264140820f1de60c5c4078f16879704dc1f5810f1cfe01dc79885df1e56107c1e08e330066171408180230052324c64b876f1f52063c0338d5d1e5a4d049819343089e373c792804120221ce43b187b1079604923b7c13702ae0fac03b8f310bbe3cac20f83c11c6617140818023003e4b6c09180450082002400787631e4e373c3a587c301de01bc2108f252666479c1e2413787d6043c73f80771e62177c79583c11c66040c758818b026e3ca43b790af1e491dbe0878e7f0316107c2e281030ede4b6c80580450082068c7938dcf1e5e149c88a476f821e39fc0c580330b8a3cb43b784211e4e47d43b881dd03461614797476f9e5a043c73f818b083e00cc2e2802b266e47e42278d5d00ea026c3a4874f213e47d43f2876f1e4e12ec0ee847b034610042938f2e826f38cc0878e7f1d62062c1f580771e62177c795841f078200cc2e28103005604dc6ae807525da10a43de873925b6427c91e93368f7b007c015804500823c9c3de8dcea5db0fac03b8f310bbe3cac20f83c11c661714081801f00563c9427492db008a01047938dcf08461ef624b80f300de04e420041379c66043c73f8eb103160fac03b8f310bbe3cac20f83c10b8a040c011801f01f21ef479284e925b601140208f271b9e108c24b806f026e03423dec0f925ed0fae2ef8f2b1c6600ac1f584e91e4a3cb43de8eb101d203847948d5d085247e23dec0d70046055c9a2934326ad1bde07480db01c23ca46e792971ab90fae37b8f2701ae01dc79885df1e56107c1e08e330206007c1f5806f1f52055c75880e901b603849358f291b9e357428b92971e5d0fae99a86f71e4e043c73f80771e62177c795841f078238cc011802908523c941d6935d1aba1ef43e3935f25da0faa9afc0231c660f042ef8f2b00ee3cc420f810f1cfe1bdc79383ad26ba357428b8f2f252e373c06d858f1d614a5e0e89296a6bb035c07080d923b63ac46e7875d037603443e3847b09320f9c28b8f2ea66b324c64b8f2901d2039406f8eb11aba4c0c6e746f78bbe3cac719802b0dee118e27284e91e4a3cb4210933523f2118c9abd35d1ab91bde0878e7f078238cc0818c93192e4d5c091879723b63ea47588d5d2606108c37b535b81be3ca29abc0771e62177c795841f07824aaa99ed0110fe614e299cc4631e594bde0118c948bcf1b742f352ed8ba6175499e523d889e026a8eccf291f8316647964c9588ca02aa648cd5d26863cb23b9c19d03c50f2e1e583130b6a16dc1098ef28df33ac42c38f2c8def3ca406f8dce8de3)) (q (ReplayFast.packedGroup 6 0xa40c151e1804a09c497451d98f1e213a88ed11d2055474e29792ca8c131b243044fc98afe3f228c2c70b2309474612092f8a39b011497751bb82a246ea86fc70b21bd26de20d89b68fc710443f144018c8610021e0c6430781471e0a69272a2ab041c8aa51c58cda48ca8dbc6d12459185e30b91c690a7199442943c5883e0f128d9c14b25f50f2e06f83ca8523038c14851a981be4c128d3c0df260d0fa620c83e8a28f05449595139829247fa872c0d923a512ae20884aa843b08f410e4a958482486214ec0f70539112612b8a94815b112405650c581da4c7a84dc42d261141561289352a06b08dc8d4483d831a4b52334c6691079405606c91d0a01f094c8d3500b81be46da801c0eb23653f0636490e490731b5c41c482f8dae20ba116c24d0459203612c880c9f5301fc97f4f9b884249a27cac0ed257913ee21584fa9e631b448a341ed83da4052795c421201d3ca601e90029e4f19dc06682e29e4b0bac86291588ae30c2c2b84f17832238da785cfcd06a13bce0eb83a49bfb15a42ab4535870205d492283548a63183c30a91c482cf09640b3429d84a60a74180432f82be04d4197832c80ab14c402a85349b9f03e4058481d8d9e173a283c7b1103913e627c85070d7517ae37085ea992f08f42db81e703f532560e590ec992318a42544a958b8e084a4dbc48309751f8e28b8538878b054c29d400f806e1f0439e800f07891ea607b81128f4703640398483260e1d9e7d884ba8e9f03e423391d68df3067c97546f781e6034a37ac25b0f511a7604580890c7d178607c8c948b8b41541174571861200ba29bc1ed23c91156327843d08a913fe0ab909a89e71c2c89c449f86120c2c82f446388721152200c2ed21e20fae81a868087830bac33f42e18b6216bc35a86a90a5a0b662118402854b0a944e289b50ac6273a152c2a516ae15ac5c342a58ae2159c5af429785c218cc16c42898cca0b02142c5ab0cbe208a00fc01f08dd087e10281f283fb40fc7d583af0d760c3401741bf9096204c2df41378b6216b41ed41278c82488208ac0f5022702047ef40ad814a09d404640779bfa3e6c2408f94803f19647ef84708037324c64b801b0b863caa00dc01b0a2a0f040838e330066043c73f801f00da17140158077015a479c99b8f29089e3cb48fc8d5d01ca4d3c3a4874f0e7a1f9402284bb07d63c9a03bc41100ee3c9a056c01b0782041c719801f00d2171408180ad1e4e011428b8f2f02264b6c37b85e11d61044e0838e33021e39fc0c586f8815b006c28a83c1020e38cc019810f1cfe007c034806500da1714081802b080211ec05681131b9e010403c92db0e7a062c3aa8eb10ee602e2089c3c1020e38cc08181132556048a089c1071c66043c73f818b23b206ec75840ad803e006c28a8069015a3ca407480df1d62373c0dd8144815b00ac00f806d0036145420080ad1aba10142e986730782041c71981110b8a040c01180291926325c24781131e62045412a824b20160a948f481230c7e1a743b18297066e1f8c10a85b50bf90456089801f0782041c71981031de604541278f17062e04943b287a309fd045600f806d0056006c28a931523d1044e015801f00da006c28a84050ba60f040838e330b8a040c128825704ba3c2c7798f1703ce0c5c092875d0e82087a056c0e501b24cba00dc3c1020e38cc00f810300363c9c03b80ad1e62095c12e91ed1de63c5c795831724da007c0568f3104a23c2c021801b1e4e47b479580770782041c7198033021e39fc03685c50056118c14293370e723574227909f269d02b600d8f2700ee0f040838e330066043c73f801f00da1714081802b015a3cac0898f25022a049c1258f0b008649ac23193370e72113c796909f26a1049e0898f25022a02b4795801b1e4e01dc1e081071c6600cc0878e7f003e01b42e2802b1de6049c2319337089e3cb42358d5d269e1d243b0873d25f6010c78b824f1e15049e0898f25022a02b4795801b1e4e01dc1e081071c66040c9354115820e38cc0878e7f003e0194011818f1921044e0568f2b00363c9c03b83c1020e38cc0878e7f0222040c6498c97077613a4089813d0a4e499c79781151de616dc97886c924d626dc8ec81ad1b9d0456089813d015a3cac0838e3309d2006c7938077078200cc0878e7f003e1714081824b1e16010c9358537031647643f98eb11b9e40447e0935a822702b479581071c6613a4015801f00da006c7938401080a19cc0568f2b0bde01dc1e081071c66040c6498c97262a49ac90a85e920161b2c366824f1de62a5418b8f16815b17bc00d8f27020e38cc00f806d0056324c64b82890a3e3c5c2008405262a19cc90a85e91f561b24366824b1e4a3bcc2db8317153101de0888113003e01b40158c93192e04dc79480771e62107c20c8f2b1e4a147c8f0931509e501de0158113022204dc79480530782041c719810f1cfe007c03285c50206008c128825704ba3c2c7798f17062e47b479591e7024a1d8c3a5877d23524bd41408115269e105c6ae8f2508ca02b200dc1110226324c64b801b0822104c37a401b8782041c719810f1cfe007c03280231f523c2c125801b0316063c7588f2d1aba4d249928f251e5201dc24f401b820e38cc00f8fa91e16093c78b824b1de60c5c02283c10066043c73f811100d201b42e2802b1926) (ReplayFast.packedGroup 6 0x13c414592450a5e105c120861b0cfe1a042f7939f274221e4917886e91771b04321870f10921f9c268938b109e1cd44219069109620142ac9359086e1864493919f07460e9c33f8681029e076c0eb841d049212bc25d87e10e7a21e4437906f11750fbe22b907316121b04321870f10921f9c268938b109a1dac42190690f32139413983ef062625f40b4892702da047c88c84ef082e22bc523899b072248bc1b58303061e4c9418c81330b36165c1a083431c963874074939e92fb13442ac9359086e249c08f9391148e2b044cd938315a10fbe50e86c10c861c3c4219069050221243f384d12716213c39a884d0ed6212c40288130ab24d6430c8a8b0d9a0c1c1b8933907de0e8c1d3867f0d020cfc0a7841d049203a419b84bb02321f8485088690e790fbe17282730e161b341838371226a39a491293671de645e432c82ad0552023c05280a703ea080c104819902320cdc1a483ef201226d44ea8fd7242216f433d8cbc87df25f452b93011fae01bc0bf84a507de00ba8bcca4f201226aa779cef322f24e429b3c2e511fe24f44a589690cb2484426082a9197a07d433d85bc88af2ad458486c10c861c3c4219069265e1394227855f20e6213c39a939308ae0c4c1bc919f074e4d9c0c68926a33f0bb44ff44578d82190c387884320d24cbc0b484e5089e157c427873527460e9c9c789eb233e115c48893a711d9115e36086430e1e210c834932f109e1cd41d3843d109620143c687d7031a194c22b861b274a410a8cfc90505f606348cf49eb93ce4e6c4f553a7860e48ba9d1c16905da3c6c47e89eb02da4e6e183922f12ed4e4e58493930d82190c387884320d24cbc0b4933904e61394227855f2736291c493816d023e266c992922ea73705a4272836d061e04cc722811f124d4e4e36086430e1e210c834932f143b05a499c8a8a9437286c2f88a1ca4670e44919507396121b04321870f10921f9c268938b109e1cd442190691096201480c82eb0cca0f04340841d05864e949d183a3074e09240749393029e41cc9cf939aa74b12bc20e86c10c861c3c42487e709a24e2c4278735108641a4272844f265e12e42af83a3074e09240ea938f029e1694839852f27354e8e20e84d1271645ac2ac93590c3e110c16082bd01be08f425d93a30fba42948d383a902a6052c27742c380860104161539f8e7a4cf43f0939f097541ce0ee886920e54e8e268855926b2187c25d82c10fc2010439e53a18d4a1ab4380539f8ac63d72809d013068945368da814f22994e767e6906909a205d49bb539b831613ba419cfcd20d220ca8d5c2eb0cca4df48d5819f074d4e661ef85daa72f10f422b539584c6194a368c6d109e54dfe9bf8f36a727068c0cf85530c3e0b02850c4d1265e15649ac81950332186422183a103b6027434090a109754e460eb816d03294e3e99781a31f594d261759348a46343c47ea923088b700dc018845aa71b0e6c1d08ed8a4cb04140a49264a71700cc01b84f0a29b10748a651eba3d61c029c4c063254d4e1e0868132a70b12c4231480b8d8a19144058ffea7071304837538182ea4df29bfc39d1d714df61be826906a94dee872828ea6f313a477540c1818204028cfd19f1abd176610c85d8a6ef15649bac61f06a94d963319364a6e702040c4519f8162467c057806300460204098926ca6e3008c098536f8cee128a9b6c11703114dae30d867ea6d31e3414753679e5a4c0c6b85365896219f29b1c59d0b463baa9b0c18b1d094d7e0ba8af4a6bb05d44e75151831e13c2398c66520322014398915120854d6e80c8805057a19fc8a8c21922a11ca63bf8728a3db0c248f6535989a210fc2ac51ed84e247b299ac445266911462288680a6af069c6e85355885616929a9c4c126a3111423a51678da2459a9a4c38303ae0e9a9a2cfa903a5194e04b8653051d4d067228d7103223b3a99fcb0505d6291299dc15f23bd4ce6139830706e20db289ac37122694cde21f855a8ff7198c3fd5335898212a21e7c6d1079d3a0671a8e81031e357a997c4d1263d4c961ad830f0266393a98fc43d0ab14c4e04180aaa6134ba404082ae9017202c33f5307888a41ba982c4e50abd4c0e07b80b0a5ff199433f52fb8c064be636e85e8a08b009c82250098722402297bc0590fca12ea977c6c90c06445c2e585cf08420ebc32a83d6a5db019c03581e2a4db3ae471a818b1d013c6e78d926d14414bae71d8e85031e359a96ac3fd005d4b3607c8112a59717c45dc52bd81f6078a78dc2ed05ce29e275bcf1b07360e7475b52b38116020423a4f4f9ea638ec2748f4e9e373c6c1cf8ec0a55713442ac527381fe0c02936c2eb13cd49ae18691e506dd49a64cd8383148d49664cc838314894916323828ea46715f406681d2879f19542e491e3040e0f3a79fc5d124b2083a79dcf3f1c6a13a479d4845870e15cc422506f8cee41ba917c27907220dba916c3870ada1c82887cd3909a615948878854a44302040574823a086208c414512f84e244ba553caa707022b7a90cc67505b648bc2f4500984f24022903c0c3094947fe0838140a3f349240a28155066d16f632486bf0b790f0633283c0a3db080c0f94fd789923f5a8f4c56d02da41028f3cb1912a205d45b94f0b9086186c785507985d641e2335c66b0be20f028e0c65924ae470415651e5804a)))) (q (q (ReplayFast.packedGroup 6 0x1c7c30d91b8893b18f424e82e29a9b353477f53eb8ad2419a9efc64107864f7c9db51dd8db247729f4c6610e414f9e13182e905114f96268924ca7c703fc26553e18ace42ea9efd03b27094cbe34c8358a3b34cbc80e93b68ca747643295269808a010c93453dd87be086493453db8cda15a438d5293909620141e045ffa52617fa9ecc66124594f5e33085730db21c6a9eac4a3084a10129e9c6df0e014f4607d8300a45319841769228a79f0bb43fd53cd8db220929e5c56321b14f26066906f1fa2130c20253c785d6098c92253c587e612929e1c3871261425611b9094a78301cc05b47a9853e1ea29dfc145027e1b7c90a4167885600fc0788166a77b03dc18053bb80c604ba89fc279227d47ce39991f2a13b134c2b1909ca45716f440890c8907b3ef41ea922a8e8f1d1c41e53b9887a18829b1c59726c549ae13e926a936f037c4db539b8af24e6a368c5ad0da145a63629168a4d31b5c93453b78d8243a27ffc6c51ffd1cbe36b872e9cb3396477653b5819a3f42220c57908814ece13483508ff719143fd53b190221c3a9d7c3af07b145d67dc904922e94eb63679270a753198433e45498c8a281a288c6cf0a2214341e985488da71b4c284850d07a24ea28bad1750ab51e063fb87808e131c2413286470c414eae1c981d2a75304b4037539d8cee4e729d2c41f0e794e8e2b98b84a73f1ebc42e87ad0e66134c2b287230c32156a9cdc4d927354e7606682dca73714f49235393942a05d447c539182ea4c7a548c66d15214e3e13782dc8bd31b8433a85e8a2c315e48b053838c760b7a9b6c26305d2194a91fc5312239466633a923e822304440a341cb839646629b4c6430e1d4d9e1fc83b884ef48540a3426184ee09829acc15902854a760ba929d06b14c961288230a60f19bc410c8211f9634e2980c6611a711a7634e8188a55f033433b906f0c7a0b7a934c6670bb549961c087a68f171c743c5522583ae39da7a4ceb71e910c8e19186baa43f062c7215219807a00ec19d51ff82aa47fa888c3ff0dc219cc8885203870a467a8f9c84d21d13d762b48f5ca3bb159438a519f8cde40aa8bfc6610c86447230ed2231085185e30e8616a26f19bc1c2913720554546328911c9e3b01cc06c809c9c9b019c8f943c7878e0dba6bcc44508e5282634e936c8f1f1e3c401497d85d64bfa3e0c2eb0cca1a023d9c5ef22ed1e7e0c592648f3735e476b81911c991e6632890f105ce098c9b4884a803b1ecc00e47438f36213a277c3a11d0513b613182e70ca5122e4219069265e134442487e710961f5c8a8918c88af107c99e44418982169208ec11d160d0f1e1398378823b0f1c584811d08ae1b04321870f108611044938af515824e7421f837d15a2110c5234457823a2c2436086430e1e210c834892715ea13440ba8558888715f422b4441887a2bd21f7c4b109150f1e58486c10c86047438783c7108505de0bb816b12c50f1e57a883313350e3e1c785850b223b3a1c7ced10b363dba08ec11d15690c662f78440823b2c24360864307de1c3c4219069023a158418c838f0afa47721c7c70b06f62bd4934892722d63eb47ae827902da26ac4da836f06d61adc90843198d82190c387884320d215840b4916b15e909861149218823b110c58483ef023a098457a922f060e0c0c159819d0d82190c387884d0ed621243cc87e71096201426883c7124e22bc545838f2232047c3a184ef06320c6c2978417067e0e7412083432742066c2f792030d090f1e917830706061b04321870f10921e641cd8927232a2a2a130cb0907de1b04321870f10921e643f3884b100a0dec49384ed078e3c6c4ff836b04c2134457a436b86de0dac183837884c32c24360870f10921f9c425878d04c218ac31e8653051e2b04047818f09e20eec239859708ed13b61bd86c104e644d41b78af50d4a0c0c35684d1148e0f0454585ef023e13bc18c852f08830cfc380411d8d82190c387884d0ed6210c834816909da0f1c57a86c10c861c3c42190691096201426893590ab210dc30c84410d0212bc837894b023a2822220c2e505da409c50443c79e36249c4ff8af5023b1b04321870f109e1cd4421906910921f9c42588050f1a134499793590ab2187c30c84410cfe1a0420e828f2482025412184bb0fc21e7c3e083c709e244640c8811d068a0eaa3efd37f1e3913b657a837b226a190c268932f26b215645608ad1124e10dc32c84c11516446408f83bb22fe0662221cb0907de2bd4221899b02da249a221c6c10c861c3c42487e709a24e2c93482b3109a1dac4219069109620143c6837b22d64cbc9ac85590c3e1864220844312fa467c4ff867f0d020a3c920841d0486039425d87e10fbe1f043f8909f01360f1c27884ed023a4e7c29c856710dd0f1e2db83c692fb4cbc89a897d151547765688f5d15e9153e2a791dca2f31b2479f50a18d46487a6aac18f1aa90fbe1f78b0915ea1b04321870f108641a42b08f5d22d6249c0b6899b0afa2b42839c41d0f453bce33b84a887df0fbc57a49eba55e33321f7c3ef156922ee20b933c88af130498343ef88ae41cc58483ef117605a44f5831306f2249c0b68a471336287613c839106d527ae0b486c10c861c3c42487e709a24e2c4278735108641a442588050f1a4e8c1d183a7067e053c493816d0316076c0c689eb09de) (q (ReplayFast.packedGroup 6 0x17bc4ff86bf0b5e2c0ca0b8b06a183153458485ef0b5e2c0c2d68afd0d7e48ac0fa90c105ca2c1c32f91bea18316b457e80030c6e1adc31286a105520cd44ff90c11515504e2d785b327970934117535d8b421c022a6c0030a994b9e35b944aa2cb000c2f79164a51b140438051af8c6e18b42d78fdd05ba0b6c0e78394a2cb504c8b2454da82615328d6c03b0b6616c40438109005d42261ae837482ef05dc9ae88ec975f16bc2d98a1b84a208ba0dfc65f0cfd000ea2b86fb037e42fc50d86a90d6a16b400190e1026e3e6c205842922ca323463c8cfb19da33d40218035175e42242968d030a2e11fc5ab50898b2231940a880e9202204748444baf8c5a18d425185851a01000e50d86b50b5a16c435080030dfa028c1ec855d24de14325b2c4bb211e14ea5a1c57b22a9028e035806d0695000e27294570df606fc85f8a1b0d5218b431a86b50b5a16c4189834706921bf405183d9081610a4210928d0b36161428284a30a5a2d0c8d691af169a054429d80e925ce1fcc005800320212d0e2d685af175e2ee45a18ba516ca2e4435f93caa5cf46b429d87ef0ebe04949738c1ea51b1ad4350850d2806330a051ca1b007e18d435a86250d420f442ae850d025601bc2649435014611d28d7cb6319c92d365a68c5697632ec420f841d19dd2ec68d78cfa96ff104c2088cfa96f716b42d8928c96c733d42ea8c84969b31242ea8c64837f1bf495f8a1b0d6a1a840df8137287e14320dfca1b16fe1bf495f81f50df61ad4350811d289e06fc2c2850d16f634020dfc421085218b431a84a3037e2dec5a68ced08fe340a0dfc3bb0b5a0f440df8bb116c612c45a0544f943610a4325832719792dfe37e85ad257e286c37d862d0c6a1ad42d886a1023a2dfc28685970aba16141ec8b470842128c5b58bbb0962513c67a41bf8c921afc0df90c8a8b3106420f8cdca807057ca0154578b5e16cc931545588063362a29ccd90b6e31c2a25d445245d286e50d864b06561ad485b91651436192c193944aa89f16b42d792caa89b09649394a1b960e1ad4350944f0dfa514ca2685090b2e166c2ae945714360bb4a2a54578c6e18942d785b305020aa41578259264203dc1178bf105fe33046358cbd189e31fc06f82b302a2425aa2ac5ad18d632e464985b7260650e45a05453a2ca513aa28d2991805513e08e8adf0df63324a26c6b50c6e1894a2690b702be0ca4a01837900ca0964a2182aaa89b1ad435086fd0a11512e37d8cc8a8930ca49435447a5463192a22c17f030240faa21c13521f251062ae92a6a87f1ad42d685b1284a42daa1ec1590622440a735ce6b287706440c68c00a4a349441ec5439979e32e42298cbca86f2f146258287188d50d62d985b100b600baa19c2b7189130ae6148c2b07423082735ce6b180550c61269052a85f04745bf4c6984820914634542d8776143a654cc6d19520c5c6074697887e1a5aa15c46507b1147e2d785b10a3e1012a14cc670b6e3202280c50121c1509e0ab81e2a84b15741ec52a3a546311a965d2cb17654a1660c92851961508e06484a8a7634ec42dd54218cbe198c5b2541f90561cb4864541d9f520b72a0dc25120a550662d685af00ce019430654178cbe492a326c5af0b621932a0ac24d0601286e2d685af1435438621581368a9b1aa431686350d6e1abc2d786a10e0250542a6859d0b164384251811d16f6340c5b88b4d0ac62dd2a0ac6a90d42150c38054138d521a842a38700a82316b42d9829b04a6084295ad2b51a014b7e63292df1895503e63a85b719bd503631a86b50b5a18942d886a1085210ac23a850d07b91d1e62a8bd5186a03840a48746a5cb043c97252198a3e128a8b2c11d16f52006366921922c910be2178800a817190c82654098be2215aa03c11f1c690f1e1e383689923188c64854058cae180c8f1540386520d2a996c62326593e767ce8dff09023e5a8e2c4c109491d0e21c91c48637453c3a1831aa63b00f498e51e1849e08aa8cfc2630ca20e143378705087a205442588430c423e94347919ea0c319441c291a1233d230632b820523c122ce46086c11166418446952fb8d8244da8cac6c3232a1d0c3884495a5f6195c301853723c5123e21184950996123c31f54018cde21429cfc6d9273d45d6396914e9bdb06446b54723833e37b21acc56509a64e7c8ba835910aa186c39153ff908641a498f533789a64cda779c4451de54ff6343902aa6eb108c20248238d1a1c3a386c3810aca1b6426981750ab64e7c9ba46978ad6155a34ac64710451a2638683568c231a54344868f0d2e18429cbc64f272d45a69db881122d13eee1c0885190a24ff43468fbaa7fb40ac343885090074ed49ee8f268e3f1ccc42d88030f5e0e0438f53fb8d9a14dc115824f06694fe612b8210a4470c3413e836e9fab19bc83b8fd50f6a1a1c911516789a6159436c91249bfb10fc6fe50f3823e386a7dfc37126720c1c8b390f31f7e4cea91fc081005d3c2e34c86910d1614c61c08531247e3c2c387433b8d9a00f401d8338865f1b3419a832f06754fde02190949fab43c47ea90768c9b109c20142838b5219320f4c23f050607a40fc53f58c924f929f9cfff10224eda891c0eb01ca0a3a338d069224519363268670a7e30e1c46d53ef870e26428b9c38522e54fb640c8720a3731b64901471f8e42) (ReplayFast.packedGroup 6 0x1d346378345186a04140628cab02961bfc09087630efa1d7c37c85af050207fc81a8a95190200344878373175e338a1b9c0c51956052c01985f306e61ce23a6c345186a04140628cab02961bfc09087630e9604642d685b3066e085464c82810e8e2f541518cb88e8f01d407180988dff0d1461a80c519561be40a58119006616b42d9831718de32e419b929b042a0cf41518c9919c60a046408bd501c6010c96987490f3a1cf21a2d0fd068a038406d8bd517ee00e49724345818a32ac0a580330b5e16cc1ce83a11972332c64c94110f5208b46378bd519020c5c0f3834505660bec140874d27ed1be62d685af046a092467184310c190bce14082fa837f1ea465c40fb80ba070c09f40c5818a165c66f40c58066515c64080430dd2031464c82390a8a31540a4839f19960bcc15982b717ee03ec076807f039e033a07dc6f90a8a515c64080c5193208e402181bf00662f5407d87468df3031464c9457190200cc02186e90472151462a814919b60e7c66582f3056e2fdc15990130392035423d91bb1f690bce66d9013037e1cf43aa82f3050203ec65c8bd51f522fdc37c8c3506ba0dda2a2c59b19bd03ee2d685b305020a1c8de8c6e818b151462a80c5037a1bfa062c54518aa03ec062825928ae18b431b92e28a8b03145fb854517aa515c64086e9008606fc01981490f72064463782370e7a1dc40ee819d033e441461a4545901a32e2062c545018a1ba46048c5502921d7c84f86350c4a2f54239819118560a0404c801119be4c140914c2b81e209641804c0983761bfe0b192bc8dd3336c07580df01ca302464c454597de32e2062d457018906fe37f8cda818b1d4c0ac81bf19961ba40628c99220230ac5ea854517ee073c16780cf004604fa615c0c5193209640ac81190d6e16b42d9900f101a3f922a2c753037e332c37480c51932329c20581591902010c01980d9278206740a2854519ba05346154ca7a20209640ac943d00de06740de81cf007231545fb8bd5194e4f02880c5af0b62019c07880ff01ee2fdc66d8bd5202a11ec2409454818b06fc66581591902010c019862d0c6e16bc2d882e50472459416e81cf028a04fc011923d2202019c06280ef01e6100c62a8cdb19b20524954510182b206fc66586370c5a0b948b282dd039e051409f8023247a320411c80430066486462a814922021ce290cc159037e332c31b862d05ca459416e81cf027e008c0688145247a320411c804300661aa42bc921919ba40c40a684970e72106c66d52198af218b431a859f243148f635480d701d6039c0688cdb18aa126424b859f206145960df8ccb22ca035c07180e701ba2f5462a8bf700fe06f406751018b5a16bc205879d2202338a8b2cc8100661bec671879d218205347dac6fd19b91ba60df8ccb02b23204021803305661ba464c8239056e2fdc0e7813f0046033c06b80ef01e6315466d81490e721bfe20d92c70dfe3372374c1bf19960964407831305660e640ce8fb5038a315461a8ca70f3d06fe64086e9037e0ad45fb8c9901e2096415982fe8dd30dec31686370dd2326416d916519b6290c809c67b2025459664086e9193208e402180330df6338c3ce91650e72039c87e5165829243f62d18c54985743f439c46e984b20dec0ac8c8100861e1401986fb1856338c37e823d19ba053439c80d722ca336c17f923d0dd2336291ec6370b5e16c4211831108063c9c09f516581d2039406f8c5517aa2fdc0dd8fe0a1fb08f480950c1808608f439c50138df6338a7dac1bd0376332c0df8bf6996b32d419f86a90d424d7265ac0fb068a0acc12d82fe868b0d140a7815318aa168466e4345868a30ac11d80430b5a16cc65a900f25a22f541898031202532d60218c6f2592079c87e4ca781b603845fb8bd5039e0b3c03f80d7019d30ae2d685af08161e748598ce28f3b102ca2c84130eef147c66c43378d6e1a84a08833725a10d1611d8cb518de079c1b98c99247a0d121b9c0e701d6329a1a2c79d196a31bc027823b185631541b98bf701b22f543bb925f00460d14189831724b630423bbc29f19710dce6158c550eee32d463781e701ae18dc35b8373050240d454a8313182232e40ae91ad06ea078c0e0836e86e71e7465a8c6f009e08ec31b86b71f6a0d1465c8313062e30448d6836f06e53ed616782fa996b1ee464c80dd01c62fdc5ea8cb919530a8c7d44ca798aa168c66d4c2b81b60384604ccb917ee2f545f7c07f01511ee6a088cb88b7b01cc2d785b1234e4ca466d847b090e0b6466c454d874231520dfc5af0b660acc15d82331901066e3dc905a8327036c0738bee800715342d68afd1612192400182e50b5e2c0c2f78b070cbe507c33f40038336000c0c99165196a0e6c653419b83260dec3168637175e0b6c52388ad03260dec31b86b723fa0e0c1b794451335064e2d78b030b5a2bf42a685ef16121924864884b100a064c17281bf160d064ea1a85ad15fa2c242a685ef2182432442588130b7a07d4426876b0c6e1894155808f124e066c08c927918120dc455a8c2b26be064a615c00303aa4d7c6154c09a4de066e49386370c4a16b457e8b090a9a17bc86090c91096204c2de81f5286a0aac047884f0e6a21343b580030d6e1a847da8a8b06ea32a41ae92a518120e9418b819a9813062c94f8c08a86b16b457e8b090a9a))) (q (q (ReplayFast.packedGroup 6 0xb72009c00b018a004c0b2851318b916ee32486bf20b9144e0dc8c5901be16b42d884fb258211ac62d822d18060f640a68c650066019c2108c4f0162315c151829f09023fd496f8a1e82cb1aa42d685b10d422f14735850118ba313c2829449269a1c02009c0c50026002c2cd80b3007e0594a06810721b5059631286350b5a16c41ec85a308e9046e01f86b50b5a16c4035806900c6059409b811b07b1004e059800b0c5a18d42d781b900260c467958fd30af212a2009c0c50b22004a08dc6d30d6a1a841e8850d02ba0c440974013801606e42f985ad0b6216ec0098501258230f408d844f19d233c400585ad0b620f7427281ad07961d543f88cf70a2e015208dc6b50d5214b408d8ce519ce17d47d889b6823733c40d686f88027002c2dd81b90be603d402085ad0b62166c374842b02ca0f6422786ff186e30e460080df081e12ec61687e10fba1f943bd90a500261dcc8d44013806601c40098fdf01520a041518c29184a08fc289811b00b11bfe0d68ce919e21be606f83cb0eb61f9498b46e98d421ad42d685b10a1a0f742278cf7187a06b46748cf1136e3ec41e545bb837203d46758cf3198e16ec60e803319fa13ec235822d19f202c4681814d05460a7c63b8ca5047e19ec7e145bb9882331c67581b919e6103c06f86a90d6a17cc2d685b10a0214b42fa875b0fca12ec22783d9085a16ea2fac0df236a06748ff45bb81ea1aa435080ab004616ea2f9c1b9002f16bc23d8f2b0b22005a2ddd30f0e0106e62d685b1085250aa062c0c5037200342dd45bd8a8e43822ddc00b0c6a1ad42d686250b621a842cd940d026e0f64286859f08e9005e00b8cf3090233aa2c4c6bf0c924ec22a2c157230106e60dc80c5008202cc00586a90c5a18d435a85ad0b5e3184601803309fa12a462c8f2b01be120c62b8ffd0a8a13ec62d852d029a145c5a88b5316aa192435f90c91096204c2dd85f10bea42322a6c5ad0b6202042358abd2685151627e93550d6a1a8409b85470a190036087800c89fb2dec62e43738b1214320dcc59103710d162d685af216508b635a85ad0b621a842169251269906e62c28c5c818b002c01f86a90b5a18942d886a10a02042407d8505018a08b41a281b9207e4acc1ec842d189e4c2c38041b9821203ec28286350b5a18942d8815d03720dcc1ec8fe108e90dce0ae81b900ce078a1a2c10901f6141467e422d821203ec2728501008216b42d785b108520f64232822d1e56163467c8be118c233ac01880d902ba10446638ff126160cc46598c7702a6090439f422d8b5a16c421484c107b10316005810901f6141462e85a30ac218d408480fb0a0a02cc31685af09523cac00b80c481f704dc0358130818b140435a85610d5216bc795852d021200fc2d686250b6616c467b8ce90a2e2d4c81f92b307b201b42168d010baa08bc64440998aca000a00bc483090e3392005ccdf002e002c608822d186a473c66e80990836031204cc099018b165c66d4099801630441168c35239e33748d68bf7021203ec257858519c2031404c92cf24f213945ea8533214e16f2116c58501f6002c608859519ba4b3c2ae85970016304401d8107207e01c496784e519c2068c66d80c5045a03a429987ed0fe242943b891a703ba2fdc0c683728597106c29c40fb801603ec6084215820e40fa0fcc31324dd06fe2d785b126e903ee0a884fd19b90316670800b182200ec31686350b5e16c428a851719b247fc2049423207d02660058c110076069c9728bf680170314655800b193215142a640178b363152005c0170016031465585af0b6602645ea819101f6315204cc0c5195616bc2d9809901f732d49e58c808133005c00581bf2575005e0628cab023209141208c99066e31ba005c0c51956052c1a287a100161f0c637400d8b6616c401c923e8017003466d82cb006608b40628cab0296002c5fb80410e72427c1a28763023218b431b85ad0b6616c401e83371932005c189812102060044082802f186a02045ea809905024fe47948ce319020b7433d82b71205005e0628119066e32640208cab029600cc2d685b3067a4a6c10a8c8119c60a04948400b801a336c16583450ec608b40628cab029600cc2d685b301f632640058c6f007a4b9461a810502420c4c19e929b042a32e46408ce305020a8c8608bd5213e1d1a005c3450ec603ec64c800d19b60b2c11680c51956052c01983172366048461a800b002e4b9439c80390ef22f5414381f881f70314655814b02320cdc63783172366048461a810301f64b92165c0c51956035c07580df01ca03a464c8bf717aa315465a807f0376320416580ce868b0034374834488cf09341659052868b00cc0068cdb045a0314655814b068a40421b9d32117a90d160218c81018a32ac2d68345067a31bc18b885e868b046435b85af0d423f7419c422d8816106c207877719b9003606281190d6e1a840068339066e326465583a121f900360628cab001a3154950800d18aa0d1461a8105018a32ac0a586ff02421d8c3be8119066e31bc116837317ed08b62d785b3073a332c11682cf05f63204140903486e7003462a8345186a1bfc06d819f0f3d00360628cab001a32d4a098c80801b1d346378345186a04140628cab02961bfc09087630e9632640068bd5050e1d1a006c00d1b9e119c66f400d9932) (ReplayFast.packedGroup 6 0x26431a847507b201ac1098512878b2f1c95f8bcc8427145498d41b984260cc45e741298a2a145c67981d123fd02a603f80a91979026604c800d187902662d6800b0d6a1a84215850d1f3633a467b81b919e213ec289844f00264b7409483c5176213f428a851719fa02645fe81d1028902660cf809889fb004c00581b9078a2ec421592dd0a26113c27d8cf10b5a1ad4350850d1f3633a427e853919ed13f63f687f1214a482419b8bfc89f710ac009800d087730f40c58c18885749bc2158329198510ae1e280be8253002c1e2803f0d6a16b42d886a100d601a4031813707b21b4c286812921f202fa1e8c41b0976423c29943c58026002c21681d50246097412d927e866f067c1e541f983f22f8c5ed8bc702a2090c8c3431181ce03845e542f996fe339c20f8cec852301140218c8284970544116c14f195d07e601a8031178d059e11a9053217d046e07492e0813312043ba401380160264009816701de046c0dd81e282cf166c04c4013802602642cd8bfc8133004c0058beb02ce10b41a286fb09fa002c0098beb03f216b40b3842d0b5e18346268c4b18b2300c0a585b10b5a4d34272842d07b200fc31a86250b66094412b8c49188e10ec04c8c5b09f611d403f802f020604948e887648133010c62580eb180600cc297841b045a026484a41f98b6216b40b383112699059e27e824b188e00fc2d785b302ce140462d82f91896147c148877b020e40fc03f943724c631240fc9034852346b4610874918ba16b42d8850525820f745e2844f00ea0a4217cc1670b6216cc01f8c5905f2039419b437387022aba17cc24b08ce03c40b3803f0b6616c417c8337978a01fc083802e85f33124021850118b6319462c841d188e090c01a85ad0b620dcc808873b0fe61e1c17c8c4d066e0f7427283c4866f023c6248c65048618d42d6862508ea14147cd8b4d23a90be6632841d188e090c6248043006a0dcc39d8787011e079c31b8259200a108462b821d066e0acca01925705f10dce2808c5b02a6313412c9005066e0f4496743378b5a16c41ee83118a0a31720b3cc6518b210746018311178a039419b837302960534626816718b50dce1258c4708ce31240218c65048600d401f85ad0b621ce484f875f25ca30849a7837323b50cde188824b007e18dc31292df286e0aac972833686e7139422783dc866f2f1473588f886234c842358c5c8497319431a862509fa0c44626824906e613fc60183370a2600cc0a5847501da147c62d90e10856316462580eb25be319420e803f0b5e15042a58fd300de315c1258045169a17fa28fc6a90d4214bc38044ff86221aa4350928c86e70c4435486a109f61c02188c64b064e313a0b2c25d20090316198929a813316b42d9828127f250da03cc5ad0b6210b4a12934c802f125c79540138016004c03c800b0b46005a03cc5af08f63cac01f8c570902121c62c8c6108522dec0dc813700f202cc08390db038e455203cc6b50d420dca009c013001601e404c8c57018a16bc7e98f2b016618b431a8527095103162d685b118ae10841ec844f1f361ad43508b7b03722f14872819d0a3e17d204cc5a30166002c31686350b5e0c4431a862d0166129c0058099018a002c21681238b5a16bc30640c5816618b431b825b04a2326c64182dd056e240204cc0b30c5a18d404c84a719da16b42d78122813318b431a85af062101e600980b3001618b431a85ad0b5e0f7c04c86e9018a01e42538cf5024725140b28942817f1aa4350870080f31ad4350842916f604dc091815d00f216b42d8842907b2113c872819d01fa078a03cc429026e06e45bd83df0d521ad45f180bf179601e42a284ff178214042c7852c89ff1ad435081190247167c2864079885204dc27281b9007e2f0c03c824701ba104c07e8041016613fc0ab90db0206041c5e092db02962f347f9825517922f1c15b81e7017608743c38758817f06e45f18429016600fc09180bf21b6209c0838bcd02962f0205fc1b917861be45bd84290b5a16c41ec86250b5e02fc15994311792175415d8bd3037a4d4c4d8412387be17ca05fc429026e13940dc80b3007e2f0c37c8079017e1d543b090db0206041c0918bc08df306b42c78be08be7163c2cf85f2818b0f7c21686f901b2037406281b9068a2f2a062c5ad0b6210b41ec80b317b211ac08d849b04b609440628c9d056e321237cc3df01661be437f874b00e61d123a5c0b307be1bfc37c85ad0b6210b41ec844f01761d4c84f809b0e8b168c062c5ad0b6210b41ec862d0c6a18dc2538bd908d6046c48080c509351bfe21683448df310b4159941b0b46321415b834519391ba62d685af0b6231642148b7b037204dc1ec8bc5089e00c403980d9013643943a48745033a429405d82b30dd2506c62482b72166312a374c7bb0082319420986e918b6140460186f9189a052c124873c8df3515c632841307be2d341f6851524911ba635a86a10a5e17d68aa850c81330f7c00980b30c5a18d425784a7013216b44a185f50bde16244a445f58b5e25142d6894302ca319204cc63507be18b405984af094e004c005859b0b2217d487080990a7a24fa04cc941013233f22faccfd07be1aa435a8cf70a5a145c49f45f38d521ad4296854489e3133c27845138d6a16b42d886a107ba0f64215850c82cb17c44a340c584a2)) (q (ReplayFast.packedGroup 6 0x403c04f807f007240fc081847b0932125c03c86b708ce18dc1b78003042a03446098c8318e2062c07d877d0ec646cc656880d197503ee00582f3192d034601c807f207e040c00984670b6616b4807804700a6002c1d680d1180a062c07d875d0f8e0f9c28b859d190d03ee23385b30b5a403c63391b318fa203463f40d180160eb42d785d507d22abc3e480d118da0e2c52040d1801600dc2d685af03ce16dc3938179173101e635b801308ce011c06b800b006e18dc2d685af191631dc6208ceb1a06079c03c83ad0b6e17541f489d117321f240e7872706de05e4596409f88620d1203cc19d0342033c1678cd2802f0eb41f3401381ce03a40c98311193a01fc3758ca08017002c2de800b002e01e400940758b5a16cc63d900f217d004e0098075047a02fca2b8c7b28ae42fca088c7e80eb004c05f80750c960c9c6644099a8ae31ea03ad457217d004e005801700261414967401380ea041467380bf027e004c005801716f633bc0748cfb176216b42d892dd182e00cc8fa87390ee21d243f0875f013213941ee844f08d612ec5ed847b013d026603a8c1700264b7405f8105027e002c00b8b7b19de03a45d880fb187602642a68bda813301d4009800b002e2dec5d892dd182e33bc07480bf020a04fc01987390ebe33ec67391f50ee2064489c81dd02060674881408d8e72427c0fc4075817e002c00b8b7b1762041400985ad0b6201d422783dd0132023409f815109ca0cfc0dc873e811b005c0058b7b176202fc08285b10b5a01d422783dd09ca141404c808d07b201ac033813f002605442a693210156008c03880d1006603ec39e9187186e2f9c3aa8515235206740a040d182a2304c6008be521520cda046c13f002605440058b7b011a305401991868133002c5bd801302364c8496140758016005c5bd801302fa005c0058b7b176202fc04c8105025204fc0098151067e084c12581b901a21ce402c909f0fca07e403a8c13186e141499d407596f60a4428292bf02be04dc03a91df00ce01b425f8481184a2f9c33d8c290602119c17f8281184e0acc84b429188f6305460084bf090211fc33d8be5183a301c0788c9481a304fc0098151067e06e402c87e501a1092e0058b7b0b5a16c4960846b182a304c240932117c9084e00b800b16f62ec405f8105025211ec09f801302a216b42d880330e72016439e909f0ebe1f943b8809f01a211ac1ee84e50e7d03460058b7b17b22f5c98b858517c1027e009800b0322027c0ee809b222a0a040ce8071002244e409084e5062604dc03380d106f22fc2094c13f0026054419f800b16f600fc2d685b10252139409b83dd00d611ac96181b90e72016484f87e509762f640fc80751872064488a92e517f107e60c69330837300cc01a8031078a2f0209fd457052104a6009815100162dec09f81b916ca023628a801302a2002c5bd803f0c6a18dc2d685b119ca011428b8cf302b24bf461c80fb182a4b0410a8129011903ee0c580fa8373002c5bd801302fb035c08d92c300fe4d0a09fc1510a661fb43e3813f01d2039c08d8ce5193a0fb42338b62827f14cc3f983d1239a3392082c00b002e16b42d88421284a3e6a04cc01302a2002c00b8b7b0b5a16bc2d88cf501d2026479584211fa63e6c23d83d90a2a139422783d08133004c005801716f633d40748151176216b42d88ced008a04145f1803101321ce402c873d213e1f943b881dd033a04fc09b83dd00ce113c04d9115097601c45ff847b01a104fe00981510016005c5bd810517c6026467a80e9176233b402280310e7a1dc40ee819d0e721d7c05f84e50a0a461c60f8515227205640818140820b33b402280130016005c5bd8cf501d205445d885ad0b624b042358c1f07ba00cc27287390ebe00343cb8c4481f7041496d40998026002c0c8818d183e3114282810901f501d660a91df1871005e00b86b50d42002c0dc8429026e1434272801300ea00c4070818d19ee30f46618151235a4c2c5fe8cb100820264680841f04921cfa04cc013002e1ad4350800b037210a409b850d031a30f4661930b03aa0d1493f407581322f7200bc00b037210a42d680990b5e01d400b860d001610a40098345179609741d08bcc80eb16b42d8800b037210a41ec84c90d6a1a8400581b9085204dc28686a90e0240141a3926e802f005c2d685b1001606e421483d9089e1ad435081370a1a004c0708151001600fc0838155042a04fc038819d02f9005e0dc800b0852005c1a28c9f00260e8437d8cae802f1ad4350800b037210a409b850d0b5a16c41ec844f01322f6c00980e100ea427c00b803119f607e417c8c870426430203ac09b222a01d45fd91ad1875084e8a3824b065233020fcc1b901322f6c00b8cfb19ce004c07080310b5a16c4005842907b2113c35a86a1026e143401f821317f603cc8d68c3b00ea026c3a4926f03f21b4a109c0e1006216bc2d991150e9208bc0fcc235049e092c8fa40178b5a16c4005842907b2113c00985af1e56005c249847b17f633e40d390e4837333dc0098cf1001616b42d88625013218d423a83d9084210b4205806d07ba13942898151042614cc3f9842b01d206e40188ce9008a4044124824319624afc63a41b98b5a16cc5eb8045037207e2215c00b0b5a16c4312863508ea0f642168d008427002c2d685b10c4a) (ReplayFast.packedGroup 6 0xe261c491aa883f197c83c43ed8d9a47e21f4c11923a50346323924081374e349bf40158c8a4e12007c453001e1d2404d8009002a03421eec5c7076213d49a643d98dbe45f21e2c6d90a610b6626c854105b10ce6366833887170e2c6c284111afd0e2e207841b1b010236018808c86e71d5c3e580b9002a0f9a1a7c6410c862bea19dc03101b21caa19bc62b0c4e189431184291fed0c5626c86df21710c4606686770722442217cc0210cee1b841ff85ed276a08a409e905e85e715bc2ba89bc85b31b2c28642cf882a10747c142c989a6158c92642b58872198c244429185720adc78a428d9bae372c15a8dea8497191c13182e9051900ae013802b0311088636683710669084e0e29104837f1eb43d78733109e156430987128373376415b8f1082fb0ecc9a5411b80420b22069c6c1217a4aaa068c03708a61054885406190961c4a02fd29322b1017631e847280430084456405b89a61562023c191031634d201fc0471be237cc23f8dee807b19042db897c807319041c2866f20f240cc82d4021914e008443a806101a2034c01f803d007221ca01fc6bd0d821afc02e88bc8073228c0be82e904c6034c3218661007200fc1c290f10802454482e884b095e1b54450847926b500f6010805b007200f402f865904e60bfc15540d382fa0e1408d80d10372034c183833b067e06fc360888e837f228c91888728373221c43d86c301a2228c321803d26d2417442188a1111e3e94977902d113a1a441e1911910c105f601088748237008443a80619106228c321838b00c103460689227114503464218fa50d9605f40dc406184d25002027c6c10c9e42f47d64021914e228c0278021115a034c86381bf00c2210c8348fa51f9a40b444186910d26218494e889680c31b049b4404f837e013c36088a6809f21cc02788a680bb00f401f86550ba1013e44b90f11096206c402805d009e227202ec0210d9a00f401f8212809f06fc878884320d222b47ae91dd1096201444988891146490c0fc87b3114100ee32486c10786122a010c8a7037e046c36288ad00ba016c02f80610c9243244258843103620147d2803b04de228c330887b009e228401086d701a2406c83f85f106f621ac9d485d71e4e11fc444404f915a198413790c91096201432481bf0d8a00e401e803f0442221c32c82ab112e0b940278681111212bc6bc4221a19221243f381bf0d8a16a44568705078645a49f993df0bde22248bb88930db2133c2788315106d00ee01d8872843b198433f403b90f6046c0fb88a3050206fc02d803b007a00fc02f82ed06023bd471484e91df2165477b411b837e22b401e803f043a21f436485cf0236220443f85ef10e21b04330924a843b087444e811b10e50876453803d007e3edc425881b100a227436482138ba219543158623050206fc27288ad00b600f401f805f0602196c36485cf0c0617bc0fc88b311a60dec861883883f31984821411b807a00fc08d41bf837e223c01f803b25e222b401e889d11263ef444388a30cc205ec44b41e790aa07763968814837f06fc0ee90c911850776456803b007e4bc47e2855d2192232c46288b5087a443c33088d4837f223c01f803b25e2210c7d288ad0373224c45186611a72225a0c9c6610c8644820bec03b007e136429e850e82f710f488741798e6621348c141379c42354c0c78e748253388c6aa8e7682433b749bc8e2282371b248a241058cb20aaa081cd211c36063470340fb829e38e2069c3711cd10346321905c819f094421385e30c1902a621093ae80fb05fc187922e80f70e1c1bf8a4a80f3037c28e40538e160dd2028c2952261013e2b493f4808f011c7c384811f01011e24384831ef9004e01c85b30b624572000c0e10002004c06d8bbf08ce2f24961809f17c6011c5eb85d5001616b42d78bcf28222f1c2db8af68003004c07480010152046a000c0db0002165c5fe40018002011e24b80508003004c000874f013e004c3d48467008e31fc68085d519d1011e2d980130b5a403c00583bb008e503c68040478b5a16bc57b400180fe004c23385b30b5a403c06b86b70b5e000406982cf1062011c028804f18ce31c463680030baa0dca028c5af0b620b62027c04700fe0004009907d007240fc94b813d037e000c00585b708ce16b42d78bef198e31fc65d90990baa2e62023c01300fe035c00080d3056600e481f810308ce027c2d985ad201e013c0288c8d188a31e410a8c1f03160344090875d0e821dba000c03900fe40fc081801308ce027c2d985ad201e011c027805300a2035c00580370b4e11ec24c849700f2033c6768c8d188a31e45de83ad042a03ec0d181e7183e335c0c580030e2e1c6406881210eba1d8c3e387690e4a1df41f3807d00f6000497a85190aca18842dc817b069e1a6a068c5b30b5a403c944880d1991033e2d980130b5a403c04f807f007240fc081847b0932125c03c80d701a2068c06740d188ce002c31b86b70b5e309c6128c3707d2079c07d85d50f9e0dbc6188aaf0f0e000c1c5821c819f16cc00985ad201e027c03f8039207e040c23d8499092e01e4233805101ae002c1dd80fb01a2000c06782b3020a50a4a2983e90baa0882082c497093200e403f903f0d521ad42d689c70aca26fc2968139098210bc17a919681f7073c16780ce81a303342d980130b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x63469548f9808e380a470cd370322381246acd7503223922469c18b031a34ba191c6230c6618b419182aa91a339ac5e2943b1782062c5e148cf9c660e8471b429185220a32465c1911b05007e05280a7003d231e19882aa918b26542f88992918709340f848bf9fe20f1c1ba48bd8c4a18dc15748b9810204240c448b7803e02aa45ace4103163a22459ceb10cf63b2a458ce9d03163992212ce271ab2063c73d4407884a101a456c18f1aa1229e040930c914b0e841cf8f469147064468b48a191420e6c1d08eda91433ce41ce8eba913f261c1c0899a913b1984a10489b805e0bf41dc45498c86191c2a44897808a010c0208dc691270a6c17d488f806600dc0188d24911b3afc1208ea49113091411f8e2a910f08d4118823a859f103c1674885894a112c202468581ce1a123e2c7c51c3d20c6418868491070d6c35d4881847e0914751483181d620c243fc24104923bea3e2ce170cf6389a01ac0350b6e10643e2433b8676429480a487d849a01ba43dc87b1c7a090c715487b8482092471840fb8dd203ea039c073234d21ce36683470e011a0e2898fd081b31a0c6d380d91a9121c6438887310eb039406f8d0690e7354406c8dae90e3038407480db1a2521ae78c839d1e6521866ee839d1bd1217e1ce8dd08d0b402c8018dd484a7094c12c83388d07038406d8d0c8c1f1a1430786828c070bb417589e2885b10b41d780a90c06100a418c0dd1b5d170e210806e850f0a1c4fb40e381ba038c68341418b8605022a5c7010a9615040a145318a1a14c2413c6570b931b242e446f58d621a9c21984270a590eb61d686f49047189431a84729023073c8aa423d808601046d2423b847608f412382391e2508f611d8f09047a3c8211dc23b0492091478748018a4609da3f4c1c70a591e968a9802e820719e431f40198f4a040a008d0af09d2004400c86f48f9f07cc28e400f882a003a1e6c3cd005d1f2e36c891a86a30994328882306a11f2617689e08f8f1b1c8c547c38a1a3fe23ddc4d30ace15523dcc26f0b5a195c31f47b384ca2142191c6cd06451ebe129829b06011e8635286b90a111ba60a6815102a63862253c6350c5a129a1e2c08701120b7a182c3050d860f12338c67110861ba23cfcf011e960c5c727479d9c1239c40c88d3a8f173b64727818b1d1d07c60f8822e8efb05dc4d047778dae1b645724773831e063470e453b883614ea078c0f100dd1dc63308a908edf362c74d818f1cc51da6128806e8ecb045c35d911f03111d8e26284c300dd1d7e470856d0aea25023aec5650ad224fa3a4c7491d8d1d666b98e4703223b422eac5d5238d1d5e330817a8e9f3f640f9474d82ea37f2300c5b7083218023a5c8550e5a45c23a4cded1c7d1d1633b8fc68e831aec28483bb0015187630e91708e77018c1a5472b861e05fc1b444518cc2099417683810e3a11f48e4882908a11c961328fba84bb095c12e83388e33199c3308a708dff0c9c107421f84e2087a37cc32924dd0ec621683b107b50f5e23283d68bbf020c2ef46218c8a201422886208deb4ccc22991fa8dd716b436486ba86330f0418c83a289e31a1c34884f08dd31c4c388860f0d0e4082308c65723c5182624180bc8beb094c19a45f38d320d4a23ec2650cc20bb43c59244871310f492790e8857b1a349b442898c2209a438186430cca0bac389884b1086213c80c88050c423f3439a8289057a1f044be937d07120e9c1d180df08fa08f48a645bd85d24bfa24cc7072771111e22383b887cf02bc058802322f50c6e0188035006e00cc7178d1908d638b210ac6e50931012e361831a800b229444a8005009616f4467404d8cce34e2025c215009622c42ae85f48097182445f40078ac64082002c643000a210c3894005913e001c00285bd11a1001600285f11135001e2f98215000e439c4424007901217cc10a85ef000e001632f8004800f22dc877906d118e19a445c400590123e940038005009a012c36b93db1a72480c41c882f07ce481410d45f3911a1b042f987e926d11b4e1a390048d8b10a434dc0f90995196e12a834a8c970e0481588551f721cb4388868d1f4d17d601b86550d9e0f542fa8f628c131b042f987e7109245c210ac64f042917fe0ef81e100dd17d6018803700660f547de8d7d1caa0a8c1988f3f004a00a49dd8fe68be713449c545e38e26407484e45bf8cae09cc1b89339041a3efc98445bd8c9243244088035006e1afc2df4215806200dc21e871320761162010c021042916e601092e68b530084a2245a780421b4a288c0210a21167e01092d4879f00841e7458f80423f5a24fc021093d15c6010857083fb00840fe454d80421bd2158c0210561151601091328a630084304452f80423f2228fc0212309147601090dc8a33008486f45178042436a1dbc021076d144e010905e8a1b008482342fd80420bf2280c021207d13fe0108ff289fb00847f6402f804200ba037c02100dd13ee385818489e708e41228dc289e3438c2aa42778d6a1aac35886a304ed133e9f69368893b15f49e4449982c247da24bc30710010d6636c835889271b049f2441f8c82107a1f4c3e900150be62bf82f8856b12c415a44758e1644fa03cc04100f1048e218812288cf19dc24e4017881a005a110c307044110e611b876e885f137c9b3442b8d9a13ca19ac6cd0669) (q (ReplayFast.packedGroup 6 0x2d6e1a88b110aca1cda59ec0070db22cf4566866d0c952cf644e86d90c952ca6333861c800f001c5758ae9158a30945704007800e2c245688b070c861e9e2f18af4800f001c182471f8cea08a42f64305860a2c54594870d8cda10fc8874305a10e0c145b38ba70e3e3272320c6450c822cf47e08b9c860b421c36c86610e362154824870d15e5001e18280070cc222fc1a8cd39207a2c42003cb13000e2c9a182c30507021b6464c8b5b0ade40f43d388551f721cb41a890c9244e4e4c5cd8cad841a50125adcb5b0cc2192a64cc6d902ea159426e430599320c145404c9d8ac63272191c5970645326636c8175193215947d98770919f2bd45688afd119e4272003c6d90cda001a655c643244e178c4218ad11f4a4c0234cc2ed07d517ce2f993768d131c3c421906902ea155c2aa861f0d321a22144c37d0511329e33992f88ecf037c3b391b4994b107497b4c9f83ea3ef264ec175266d326e26993908e831aa43a04c9982ea208264ac6dd0d9248d2319c6331929232e4658ee2991b18ac6468748919f1ccc42690c8887710ec62e44ef919e062c2774c97819a19dc17a916e8f3b1ccc42692268ee71e743b98d4f0316348a101c37506ee0c241018338992b38646a5818f1cd932361cf88b299174c8c0e94c8984fa0c340f94c878d721512604cfcb0e190cee020833a918f18bc31c84a8850f0a1c791487590ea302477e823f1e4122fe32191a086d722fc463836a9907489c8b889b899031a8435a942d001530261238c089047002c1dd882297c72f8c4bc45458a8a0dba18bcec31c460c5c7544c7f806600c469047418d421adc35a874098fb0ebc84d4c79a4e6513463ac25b0e010a1e6a68eff050e35aa214c429224d31c60d281ab1ced01ee03d889e8e473d2475b8ed707423cd20d0cc7103421c8a638ce91034a368a637c045008236b2459cec711663af2373c6e70de6056499344ef89de39fa17ec2fd228200ba636c6050dba0fd488d4c639f163e842db8f0498af03e46e7913123e11a9e34f86a70e01314e62988fe8f7319dc3dc46e38dde1b8c35d4c5581f2475a629c385070623b2624c66110410dfe1bf8ab48e4b19443924c278692309a369c6d321f118061218600988b09c4017432f84060cba620d18f21fd073699c81cd226930e67d480af1b9e02142544bdf987e243e62f818d17bd228e4518db28fbf393c747818f1af5106620c8e251aae063c73c4419883238440c68d2c883306440c58d428137026c761809b121e1f7a209c41308323dfa61bc5a906dd067e6ff819f1d3530d636b861c906b1c1436b883520fd30ae1be93b2984f0d1c0374c25a0961c4442190691f4a20ea524c381070a2922611c33906f130862cf867887f30fe4017488380a6220c1ba4c1f91860b8a60dc643206e489a168c64320e10b1616282d10c7d0fae32183eb244d30560d68daa9823144c9b74c098486092411d833d1de12fc65f88c63184606bc6294c05821e466a007c0e5001d133e33084ce9803057ca2140fb829203ea5ffc1510a752fe604581888c13037c30445bd8c8e16f2228c64508a10bce2b482f296c70e147ea487f81ea2d8a43ac24510fd1bfe074887487af10a41eb425584aa1bfa105c60b041510be225842e97ef19949ad408d81c202320dcc3a1037107f638581fc97e32fc40d181a918652fc666a81a118850bde60d82f718bd2fbe0c68bdc97cf068c0d38da097cb2f140c24be386fa261a03dc38300f52f665ec8f3897b70dfc9e14bd9a6ae3aca5ebc10f005d2f561ae839297a73ea414c8490979b01140208df6895b18bc31c84ac979729c42418b64979318d431684a8978f15fc2524bc58e16458a5e1c70b06be16a435d40e788fe120c6c940db81b6039c6eb488191023a841208eae9197232c72b4bc191423c7c7a6839f1d891d765e0875d128215bc4aa4bc192b6258c2b1894a977f40b4819821c977b16c42d786350c5a4f525d8cbb101d2039c79e4bb19d7603ac77442f7831630fa17ac2f705ea01ba5ccce451d9e062c74646119dce39740c88d868417082c3084b7f8cc21ddc5bdd21d0d012d966cb8d17031e36825b1d2a724152d4623b863d03e61432456c8ad1f2122c64588eee93c70ddc1ba82a3067127864f08eee91c3190c322893a81c7190c1f5936881b3038c06c48ad890e37e2319c8e1031a062c68f43238646382c4f18e7286470c8c4f1818d1a4d0c8e4568e1e83df18cc31182ab064607ba5a6c065263122964528ed4808f011c70a4b2da8662faa572c191062e34c2071c0e701c520c632c82ac8d0b1a144184a1f943e3b3a55ec0b100312a46097810b117d240614f93028253240409442bb9d2e39740c58ee68523181c037428d85220a3415d8f3686d70dac1bb4a719cba361c0c78e96949744c490748a59aee0644725462b9d6238cc0c88d5c80bb18ac02e486b9d6a22944354a1f9ae2063474641f19fba07c419c49e19cca06446c648f993c23ae246ac8d51da5234e4698a1f1c25011e47c8047031a347250fc1911a89278e0c581911a79228e4518d9693c3357c0c88e3488df189431a846e91670e6c758489b91663b4a1e6c50d079a226a3d2d25d0e561e924e8c39b1e590aee15d8f0c93630e747a24945a58a313a49fc571200105860b091de921f0e7c7a5429385420a4a480cd411c1e) (ReplayFast.packedGroup 6 0xe9c1a1817302e206341338739077a1c9a31ec5470d961c022f3c6730b5e415c2b145e3823a297a2b1c1cd147a46e457a451183022f5c1fd868289db420420443ab8ca2134c17688151096210c426884f0f1a2014834876b0e6a016c98f861f0c32034414790430d02090c04a841d25ee07640ca814b075512b678d8a79168a4e54510428390961e3455b84ed13e5073642a872d0a11061e0038511060e12b42f185e7172e50bc5b584d30ac610fc0e68a23030e29ec03e8391201248bc0b481810ab61ffc4028283168e50bc2ae86cd1776151c331864720860bf441e864125950a0e5b58b970ac6134c21f855b0ffe1f5c81c8bba830f2dac21f856309a61c1c0c38b470c7a1ffc3c6828317663ef40fa824b177518f684e8b6a830f061c85a41cd96d650bc0e683710ac63dbc2cb855d1ed22d1c2588bba8c530e1483b45e3895a1c1c0038511060e18a4001811d0c7a2b4421f85e314262dc440a884b10862014834864914ce402491781690ab21334215811d16e21b745ca8b91279e490c59c8b8b0aba46da324c78d04c60b9c276828322ae2ce464f8b8a8bc7178c3288643144118f608e81cd06e216fc5688aeb0ac6178c7b7864f0c922d042ae8b788c5312b4612851b158912b62568af28c2f151c30b44ad800e144425686291432194408e8b7516be0c1c36685471752198c17687131096201431e93cf0cfe29b459f85ef00fa0e44917855d21ce06045cf82fd24862e94320c6dd04c118f65c3878d09da092c59f81f51f7a233a314d135039a16fc99c8391036e29b45af8b9f0c9243244258805023a2dd42a38ba905d61f043fd84af167e185e2ae85a4895b12b45638ae1207a21543968607902a489c50a44ad8a22001c89a85bf06f60e442568ae1207a171642a872d21922bb2256cb4f14a62d6433786490d7e12b2288c5c5161214442f3cacf0e1a2ba22e2c5110b8a179c5498a9d0bc6190c55045e7a29e210c83485e7213a2baa2f3cb5719562da22e2c511184a171454686d90aca1dc481045c58a2230943619167158914d636190f122b22852288caf3158e2bd4288914f244e2a7a288c8431f4a40f45704509a44e460c59d4323864604a2256c6d922390b7e33a82de893b1f9425e430581ca4bda0c3c78f09d9013608e8b7c800f0c145598305000e0134a17841f15e605d40c38ae8883f428c58442278cee31b411385fe87eb4b3c3b943d5957e2c149b689fc876f185c53543b58c1641d21acc67307ea18142f3417d8dba181c1129310809b0d642d18359009a12b4066857d20de1294442817d1fa601b41da8af30d96151c1db86ab0b3614221dbc17500da1b2c2a387010b36142ca018e8c876b48040db822f08cd0d6602685470d9612b41da8443083e13142be80cd0cee130c85680ab076e2c241ac8af2876f112c31a862909861314365854708860f5493086ad0d56143c00c928b06ee0dd41068c2706710d66851844b0c6a18f431c86290d9619dc90083b714121a7435681090a1e4a2c2e2939d06b2309c49f833905360dda1acc17506b10ed62be93b5093a3f4c1da8510883f03342be8bc9094a107c7e986ab0a23498428744ad8d96013433b84430b5e31b436e8af3044e17fc20f84ad0a222c22256c5af019a15f49da871f0d0612b4996811707a914463b184c507f6165c85185470a6a4a2c64a834902be0dd42889341114e2e6229ac1750a1604b41acd0ab06b22ba220fc677019a15f48378c910c7228241ea4227844e181c97c43d58c7219dc2219261242a485c289935900c6080c9898018809b0f542ae906d098215f42a385a50a6a107c53d8a7314ca29ac604804c8a6b15f433981bb2669107e30b853517724e045d98bbb0f56201420f453584d2434429a461797562e745d3803917451266175864517ed0f5630b826906fa0f5457993810f561d3424c8b970cc22e4a1eac6730dba0f5224cc4990a6b434c29a461794f62994535838122b50f56134837d0c824e043d5874d172e2e4c59b866f0c2e0f523a6c7ad0e6605d49cf874c8c832eac5d38b850db240b432082eb17ee21623a6cc9b168d12665dd8bb9168e16ac1eac64509310c161ea8305160d1c2608e8b1c860b0f5455a83d5000e2bac321830508862bd4560817509a64ffc3894305948e22ac18246db82b2485a1eac3d51562049c5784671870a28d21eac3d5155222fc3308d3915550f561ea812715c1146e36c856509a619c21ead22710863e9433086d9070240aa1aac0cd0afa325c13784c31e4e129410c9398860b09a41be830517522334144435183b6076497b430589a605d40df8354824f05d47858381037e210480e85f2800f001c1828351172a2e5c5928b57172222743218b8702ea10fc0698b710d96151c321843f01a62dc42d592271096210c40987d7100a1c248348a130ab21334345851b1672157428483bb07aa049c5c5451b8962005433e83bb0bde17c49d68b8a86a30c14003835116aa2e3c8438b2320fe2e1442a90490e990d46182800706a22c84587940b163d0d46573889d06a21b5c3254351970230945a94305800e0c141a88bb916d62cc45d583e50db6134c2b1851b19390d46182800706a22da45db83e50db62ea42698563213a146e3fe87eb0a350d4632187a715a10c161828007167a2abc333835110aa41245ad909d1555))) (q (q (ReplayFast.packedGroup 6 0x4e4099431991f243341cd80948587420c3e79254857f3104149d27b06950a2e9788f2b0629014607b8051241d063e0c78e44850b019439d428386ea0de41e392230d6e0c3c3e1424b831e3982113c385144908862dc8475158507367308eeb032236220e4c2e50c1d070620384ec833713c47d941878c46172a0b9c18b1b2d043606480ac81a73b0c9b08e3a812b38ec76181911acd02461c28a4280d7358478b8ebc80c304a41ae90cc80b704745ba403b800e061c00d805b0afa00ec03089e5012201ac0028a45070a1c643bb80d3089e2c1423d902b10b221743c69019100a1cd416189fd0c8e20fc9e381f90c521a04124809503b23292069c777205621643c683d480d700ec2be806113ca0bec33986dd00d629141c28f3901a61594574406b8b5e1b74215803b0afa01844f282fb0d9a1c2c035810d14ca29ac53b8757149904361bd8673021a034a035c6dd0ce616bc2be806a821b2c14337810d0e62216469c8ae8821b28440bd8a0681a719bc5c28ba7142e1b64815873110b1024602d8b0880d7130499a90eb1f5207040e483fb0c2e011c08684e2807744d42df803b07220edc5848719267205a4035882114c901ae574933902d24c1a02dc01b00b6001c0c3857d00d60244030c391019a409c03083108123061c23d80910a3628ec57383850cde0bac91383eb1096213c1419019100a1cd422782c307820e8c1d3841d112209241a8409184ce034c5348a61244e206404840d381a61ddc83089f481a705cc33986dd01a505ce5c18a150db24182069c2670c0e212c42187311f4a46e450740918db240b40b9406ba26a16fc99c837b072205a401d87770e3201ac815885510421cb48649227171101ae89a839100761c641bd85bf0b8a40aa01dd135072216bc01d405b8036061c2be800700b60e440669027062244d4030cfa3049a4f44645405b800e1b34189805b00c23c6c583864300d629d44f3811d0cbe297c536871310961f5c3c688050cfe490c2f78a6f20da293c04b828b231a07d41dd85ce80d7190c23d819d0cca27fc131922707d6212c3c69019100a4db49e3824b224619fc20e84bb0fc21f743bd90a526560afc97a85f11605018689a81c52671016e0018007060e067436e842b0076016c57a8b0706f63c6c23d806114ce21dc43c89e7075604740b4854514bd0186321847b0cca27fc131881507d6212c3c69019100a4db49e391230b7a02442f7841d194e12ec10c87dd0ea20afa02dc57d00b629e4510811d0ca22df43899065109607543c684ad0982185a02dcf1b00061b7421586730d9a11ec321805b00c2299c43b887913ce0eac08e871314be212c42785470f1a201439a83a3074e0cfc0c690a1248a17bc9b540618c861b740308263102a2fdc42540618c8604743898a0d1096213c2a388050e6a0c6202dc6430dba29b450c873100c100ee33986dd0afa44d499c905702fe06040e4803b0bda47b402d403b86e209cc183853727f60884974817d06921d8c648401b80362c1400d8ae900362a24003818700362c2401d86610e1601ac2dc82790722409c188867711860d9c1bc8293086e443c579406b800e061c00d8b090076001436c847b148a22a499f8b01070a480c0cd885d0e6a0e8c1a08af30db2480c42a904910b220140ec81db09a615942a990b50c262dfc652897c807700ec36e86730b5e2bcc98084d30aca216442a9049216a291455f838520ae1cc44fe403b8afa00ea02dc3fb005d006e00d8b0715e2146c573401b800e07341c881870cee409c385801b062209347d790f70b720de4149857d086e48bc0b482e5019a190c02d86610eee089c28d80d3244e0fac4258843095e206c8348885094a15640358fd3099a0d5454890b716d9089e3bb86610c86110c066857d0a12212c40d88050d0212bc442806b06aa2bba02dcaf5244e210c834805b15d5073600d81cd160e2bc428d8a6315362e3436186d7226d073600d81cd15d61ddc51d8a7f070a1b0c8bf41cd839a1b6428d822704cf0e1451e4227a2fe1b0c54041cd8c86006c0028703030e15f423d81cd06f20bec78d8f2f16062bd45238a8b115e27fc8ac82630756210c2a88284839b190c2be8af509a6489c42588430fae20148348b03148e04743e0897d0cd62b7c25785ef15fa151c36590e7041649c456083bb1fa60f4c98f918d240e17fc0c6818f05fe169428287c48037006c0c380070afa00ec57386730b5e2c1c28d817310aa073439690570a6a2a7a0b9c6d92406290a00dc1870afa001c00d803b80fa0e440668311044e08a428881d28037001c0c386dd0c8619cc00d8aeb00761c4c4258a3b13e60e14398403b95d61b7433985af20ae12545708a3b0c8605cc3878a7f156e2b8c02f8385007617bc7928ad3067e18f20b9c6c30d7e2a620a1c11d16e1006e00381870c8619cc2d7857d0e1605cc1bc82fb04ce1c4c4218fa526023c6c00d8f2d0b3649bc0a1862b00c6292c61c426785f619cc2be86030ac6006c99a90eb01920fec017920d039249720b9c6730b5e415c2f384950a36291c321851b0e26210c834884b100a05cc1bd84d30dba2b0408e83c1263e2b7c2f781690a8e1b2c97c922323c21c020b9ca470c861c4c4278735108641a442588050fae134c36e8ac1151622bc57e88ab07821f0417583a3263e126425c85f90bf6) (ReplayFast.packedGroup 6 0xae00d80390b2e110c2ae85430b36004c0e2801b0dbe00ac0c0925d0a5d00ae00d81330056012a01cc01b06da165c2a1859b0026014402e846d0072071401ec273014e06040bf925d227616a4127802f0f863b849d083fd07e200f41fd403988da11ac00d855d0266044c14281c50a860524089806500ce3ea40c0925f0d0a113c28a925d007245e4002822f0c1a0cf410b8887058a06247b2405d802601440c0817f00360db42ae81330b2e150c2cd805d038a208c92e913b0f8600bc77083af08f1017600d85430dbe01ac0e2818102fe113c28a925d0a3a00bc09d81c30a5a0ff41d783f108f201741b38271183e4092138c87118fe052411982fb042e0404037823503130b1499e84171ebd014600d801300a20226040810c80a3004c2ae85970036150c028802b8cb2480401586df021a02240459257238211cc09d865b0d9247aa028c013038a014208dc24708ad01ae2038ecc80a3166c009801b0aba04cc0258051021a19d43a483c5027601aa086c13d031101462cd801b06da1b7c2ae81330096004c01585970a8607140e180510a5a100c795806700da11e418090fa80a3166c00d855d0266012c00992010a861d240288fa300d743fc03584e301d1014628e8087078a0a5c2568a1b2141012e1c982fb0e9218ac2768f1a807b0e4409d81c305ea0cf201cc17f24ba2f5c28e859f088d004e1b68013088a006c36f859b0a86165c8b084430aba0144235846d04e2014c1ba837905320434151852f0b66488c1868ff906f607cc1618219264a173485087010a5a1af41ef803d02362a1c5128a8300722a1201ec21f0cba0a4401e933f160a29143978b00807b047c388861d1096212434886930dae20143f3804b15fe2bdc520803d0f8d0a4656c8adb28122b5a138c051003604cc221844f033a09c4906852f0192029416382fb052909c600d81330726074c09d80c301923ea429782710afa0d4411084ed23fa138c51942219d8e3a1c0c58e3e80a3006c0999161088a0064468837506f23fe432c810d04e611e42979223061a01441028f9b039e4712028c2ab1fb607ca009c01b089e0db428a801300a60dd41bc859b0a86165c2ae865904e604cc028846b08c2029c15180a5053e0c6c14885b900fa0e44917916d24461a94770865d0cea04ec01785d107e201bc11a80e9072248bc15f833f0686228443587232742087c20d82cb0bde1fcc3e682210ad2226457884b5267908861108acf159a12ec36382f1237d0afe9178303043e0afc1678add15e62eb458086c709a215a441a42cf984a465456a42bfa45e0c0c1109195159d0a4623085430b361b7c7ca81d3027a04ec1ad8501241e19e40788283214214b42f281f30b3d0a0e302829081e31bec37980a309fe499c2f540518aba0144074c11b01d22a22028c01b06da004c2cd85430b2e03c402841f583223652078c3750dbe01f41c8922f0506074c35c8ee108f2031c0fe40518026006c1ba855d0b360db436f813300a218cc10f834106860c8c20c85970a86113c28a80f10d461a94364852d078e3e6c0e7888f10e207d4241856911322bc456a84b3023e4cf46ca41f59116329415f40f18026166c00d836d0dbe157409980510c66234419184190a861c040fa85ef112639348c7825b01e2074c4418525057e120c0738d8f03162b9215fcacf146e017c566421f823a2b7a0fac01b0026150c02886df0e0217bc2cd855d026618cc468837506f209cc32c8597008e0aac1cd933f03ea14dc1fa914f2456220c1ad884309c20f748348479057e087c3e142bf95ae2b2457e8f5d15d9046e08e8a9681d329f46128a8080a3004c2cb837900360dd41b685430aba1bcc074827300a103a61ba828501460de432c8391245e0a0c770811b08f24bcc7cd40518036196409d82be8027006c227836d033a166c2a185970aba04cc00c846b002603a43858a1d218a0b1c4a28051052b158c14a84ef071e36a473784830ecd0b1e00d813b143a145405182851882203c32d84ff0d0a08d48d88563058b085c14a82c70293052470d814d1d990a5620d84151ec1085e02180411b8903a600d836d0b3615740998019002611b4230846b0b2e150c2278515128a158c1c980e9039e085c1628c2f18a2062c606421786a2400c277838f1b52386c7648ecd0906052c27483d081d31bec2e48495050a028c099844f052a03a41678217029305440a48e42859f0a14052826f049f04ec2be42178a2a3ea47ef8217101e009c8d88235049e17a420182cf112e0b1e99e92f71eda120c6f140138b36006c1b6855d0266006423684610a86074c09e813b1f5203b403f8f95002609bc2be8499058e0bd437a86a6852b0a5470d457da1fe196c4234563916a3b2a2a8d21f1d15151696b8c4e8a6b27f44f8850993fe30944fa436d8af6006a14acec91d9a13a429a4051a41a0bec8069023052a0144056825b06da19e418785088a6b39bc44d91e68a234a1c09a91a525024e1a19ec27921ee0a5c7d79051067a2d32284c59f0bd513b61c0867089c70e748798aa6895b093c80b449989de22ca24ac13b21fd101e72181911add0fee2ee867887ab150426c86df0fd206040fe43d39d8a06446b443bd808a01046ed43b79d8238e40c88d648757106c8c343558a7a41aa1a8ce831c6e062c75e41399b22062c6ce4133826a)) (q (ReplayFast.packedGroup 6 0x28ba074c39b280e089a04acf991cba13a47c240799cca3e7c2748f8e80a73d447428e3b1ea6377c019814d0836010406f86f0808b09bc02282aa807b06d401cc039001200f49378b98807b49bc004801b05b200e40948379053e0a9c1ba827300a6040c2ce80f1007a01fc9908bd30bc211748f886f7218a19d403e9223027614c404d833f057e03a201ec59d01e204a41bc829f24da006c16c86df05460a9c1ba827300a603e42bd81d306b60e4409d803d00f2499c23d84c308821d8c055923b262608d4012867304660252078c00b1832317461e92b919ed02568d8801b05b214540ce8bcd012a1bec458841301e2076408081db23ea4cf43aa8e99236a37ea078ceeb1c463b8c75685d51db9025606983a11b663ab40908317056e28aa03cc6df01f20b8403c8701014603c434d80a5058501e607c843105061a6c33c91f0807b1b7c07c859d0d421a8c37786f30a5a108c247806f098211748f8825f0bca19e201cd26f0072002400d934101120714081803900124d049668c55098211a42ce801b0af600f201cd26f21120dd402981030b3a006c004803906f201e41af859d0dbe060429784c30b520d8409d8763192e08040be81f30586093418c4079803615ec2d4836100a604ec0f68079012a028c14284ca80f30cfc03c80ff0a9a4f8c150848f21423f3a0f6c01b02760d8426484c70b1e19640f6809504b20a4a0f6c65902761b7c1af817f067e01e414d887d0a9a2d4485087011f561fa203cd0cd073623e201cc5a903020d7c1b08053020616740048c55259a11a407c87a908ba1194151801b0af604ec0e180790072026a0f2ca27145a28c4519904f1451062614f880d18ea4ef2099ce6103163a62089c41b081e3e4a081c009003615ec2a185a481f703ec45641019cae062c74a40fb88fe120c6fb40e78112074a03cc1d3027a07cc5eb851d077214ac03c409d80824cf203cc29703e62f5c297859f0766040a039c0731a52063470640738322062c69f405d80ba346c0c68e0080bb06440c58d3280931fc439e8533008601046e44045a2de07b414b403f81f61ba4022402b8aa23b32009cbd118a2064460640098012157c00d854106da1b7c26c926f19021b2c009859b264200fc004801306da006c2af83150dbe49bc9788597015204ec09e854109ca166c9908049244202bc05893030056158c012806501ae0a140a4822b041e325410b800509de3b34440841b0e7d01261d780a9041623042e180a1005d00ae36580af01620214142906f085a152a009c59b00120db400d86df0a86165c2af84d9062a1b2c09e813b24de4bc464080a90056082c1a585c30a9610b40618013007f0dd44418bc303a500ae1bc8013a4de320400d92f1027a1b2c26c84e50dbe14540358759003201541ea81c30fda1d948528bd118a232fc0398bf280130db400d844f0dbe004c2cd85430b2e1574099802b00a60dd41bc908902fe06041b0835f0a02002423587a9014e0a8c907831b00924584221852f058607cc0e1803e80930a8c3d4818102fe0d7c1b086df009207cc28e81c30a5a0a5c61040498546012416b8f94809304ec01c803f807e1c8a022c0771d8100fe374886b0d0a1b7c28a841b0596012c3f987cd097e00fc29286eb019e106c43a933d0082011402483a110bd01266d3867b1b6d01166e6867b1bc100fe342803f008a2f04177848308fe374a022c2cb0fe6106c99e8079008a0ef46f3839b1ba500e605184fe80130db4009802b06f219641ba835f06c206040bf801b0aba165c2a18049001245842218d79007208147cd81c3238900e63a782aa8013006c1b685430b2e00ac1ba801302fe06041bc86590b364224024850106be0d84029855d0266145401c813b03860a6c87f800903e5012636f850d0a3a11cc0fe852c80130c6c32c8281089e012423c847300121f0c1db81e500ee01746c28e5b03223b9203bc14b029e388202ec101008221c402e90d701ce01dc120809c820334540fa8db081cf105420e8f8c813b01dc39c92f70ef207ec54a8c630906365202ec87100ba01dc120805780ae01140208df480ef3c147538dbf0f46356a02ecedf071610540c88e5280af1cf497b87e100ee4c5c2418df48093093422f863f059a405c7ec8e4d005a32541ed40098dd221c432c8281089e11e423987c303ca0024452809d21ae015c0738041009201746d7405780ae017444640e7a67a115c20b8f88813b21c4028805d18de223499e405d8a721fbc84f8861073a3c746b140518822105c7be40098dd221c420d82cb00961fd43f787f30efe427c3d887cd00a2435c02e933d0082002404e8d051a1e2a54684405d90f6017424180e71b7209246e040e78482090c6f0405d87a609041248f0680a321c401f8051262e120c0738ddb152a36f2028cd9907a62a542558f028073004c1b6859b0b2e1574015908906ea06041b083790cb2070c00d813b02fe140402981330a86145415581010cb600e414b805d00a21c8a040c28325f1017622f863f0cf20a0c64a8f9b0bd50146374810110e20a042278479111e1f0c100806f081614e43f7909f00a24cf40218041001202746854051881614e43f987cd04762f04213886b136e4c5c2798dd2807314dc0f690248057006c36f8543002600e401580810a5e04340e2925c8097106c25d908f0595) (ReplayFast.packedGroup 6 0x16bc1bd8399271e157c8e590eb07be215c49040438006015c00583bb0d5218b431b85af0b661bec963804310e608bc63d80a302ce0ddc12a82db09da096e6668c0f07d2335a12ac62d0726073c9c74167833a0dc42dc88ff1f5203a2051c057001600dc1dd862d0c6e028c16d92d918a61a145f68ccd181e27ac84540a38c5a18dc1ca839906e25072021c00b07761bec96385b30146015c31b86b70b5e0dd4021819d0b72498c0b388ff01d2073c61b40e9801600dc34280e917da4b74376404386ea18dc35b8043049f00341b7404386ea002c1dd86fb258e161435a90b70006015c31686370b5e16cc1bd835d0abe113c931839918f60b748e5924908f643ac28a83df04aa093c00092dd008633bc61d8cf903461dd212ac5af129e253442b424f80160eeca28423b80ae002c6668c0f256e30c2113c2570669033e31b862502be4afc19480ce83ff01fc2968bc90c99049612f81fe819f0de487f82aa813313a409240578132168406780990a8e058402b85950475026604c85a30d5e089c3a080cf00ae096a113c5970133033c35780b10b36033c02b824f00160eec354862d0d6a18dc35b85ad0c4a16bc2d886a100060264296926f044e46b45e4864d08061c044398067257e4c2c1099457055e147c171830109da0a1a113c0cf049e1ad43548099004214b402b86370a8a1be405f864d21964552107c15302a2313204cc099019d07fe6348c8e819f015c06782270b42015c0678227049e168c072c00b077618d431284770d6a42dc0018cf717ba306467e8cf101ca13a40a68453166a15a42b2804a819f015c00583bb0c6a18942cb805988e6016202bc0570a8e4b3c06781ff001a10ea0ffc5a100ad033e2ca8057801a015a02cc00b07761ad485b855e80af093c00583bb0d5e015c2cd85a30e8211bc43f932117fa33c467b8c3d183233f40d6848301be46d420a84e9029a42a202bc6af00ae0164058c741259d016602b824f0b2e02c405f80590aba4c845e4864d019d02c62cb8057049e002c1dd85af0b621bec95f805909ca15749908bc9019e1024201851524de019ca2b80210df20c4c05890bf00e20a04024813f18b631949518c4700aa1e040ff413f82a23302024cbed00160eec96380370092316c6328c5917d6037c22b404997da002c01b80010092461c3aa8cf919de469c5fd40cf8d6a1aa42968099807647fa03cc9ad137a413c4d14059a59e015e21d86a90d4225140c486b500160eec85b824f0b5a16cc2cb855f089e01e438092c70132015c051805918ca4a8c96f8c0325322dda051c2a304a90166a2b92dd0002113c35486a10312002c12780370b5e16c402c8fa917922fb42048515052622ec67c8cef09062fea02cd2dd0002113c00580370c5a18dc2d785b30b62029401780590a2a04f4149847b2396100c5f682dd014622ec1cc933900f6333202cc15900b1015e00583bb0d5218b431a86b5169214b409f84a300024b7401d91cb00ad01e635086b5049e1aa400583bb216e157c2278597128a062403c85ad0b5e16c437d9277007e09c4151820f052219349a580cf08f614541498c5b18b203ac02142938002010c61d818b182d010e00580371176012c0218c8485231aa435a852d00b300ec0a2405180a210346734057801600dc02c805719dd0166005803700b21fdc39f84e9183a1f8c60942718d6e16b42d993f91845093e12785910d5e16142c5858d0e8209c4113825b84764cec12d91de84e3002c1dd846f0d5e1d0435486a119e233dc20d827124f2144499c83e684e34c845fe804118ba0544000800b006e10ec60c91d709d203dca0c873f1942091c680424f8b0a093a12fc23f0472319a127c24f04be164400583bb0d5e162c2c6874108de317421d8cc31202512493e425f8b22093c2c2823b84763172127c24f0309096e93b80be849f15ec003424b8e82477a11dcbef187908de194809a846b14a4291842a80a3106c02842339b12092c74c4227a506317210bc2b9114504e609c8da8841f22041228889047e062c73e42059d6238cc0c58e7e84033fec2014079980e312c0c58c288047008c87c807883f714641b741f58f4a060401741eda5e210b418a41e58d0a08f470e8ed51dae014c0a683aa831f106c84882ca82fb05fc1ea92f0829709cc89841379c8235b40c88eca808b49d4022407380e604da081cb270ad22c4a074cb2d189502564698424810703e42ef40799902143c34f808280bb054c0a58e4280a73a7c75582371d4100e602e8d46801349bc004401f87f2129200dc3b50761002600f80390012006c28a85a10b4607547b38e451ed60e3c0a680530fda0b2a029c19d214a06d40dd8e8d1bca037c24191b4807b35c40c78e8c803f00e40ef81e10012006c16c83790af616841ba8273007a06f41b78ee1023e1a9491181bb027a1b7c2d1819d01d2007c23d83f307fe14bc64b85ff0466432c11a818900a60a3437d8a39012a01e479d867b1485007e08f801f02fa028c87f84ff02060a3414b8a5d14be29646128a5082fb1c049758427050602ac0138402823f3e6c10585c282073d3c04a86fb21fe196c4138079051a0a5c00f81e5023e398c7178e551c6a365c2db867b09062d8200fc4710a1a007a074c3df067e1c042f784270ed20a0c27e931d04b60a3414b8a39067e047407488570f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c3489247155e197c2eb85ef0be21c04597832b103906a63219227108641a42ab8555087a1a2c3448b0a834f455401a418992e2258c49892271066210a0bdc85713ad0446330811102bf263c28d8990827f19840b6882105a22ba209ac0010e1610ac87a40358abe1b2c8678135007642dc266815f006a05a40728971127a258c21e8389027e1562072c91d0aca246a01ac03b006a249c330816702f60e040724035833a1ae49178c8711fe0dec33282eb0312219c4b8893d10d2489c1f5884b109e12dc25c88050e6a0f041d183a7006a0924376418981ca059a0afc8e102be19840b3818902f6069c0b487f912aa22fc9e6418982be0e040c4417b925e24a40bd892c834f321c1bd8188834706844ad856712c506862b6857312a906260af86610e422154396922702cf258449d817b12b1057e4b8893d12b6258c86c90bb027f1b0c35f8733122225a44268f31102a23f209ac55f216e1b2c8678276826315b49d1412f8ada04ae2b98ae0824b489c4218fa5279a2adc0118ae08247210c7d293cd131d04464e689c302f626a2078c381122503a6923891681cb489c4218fa50f9640b2067c051083101d691388431f4a01d2062c7590e92021c0d481b11b5102fe00c9321016302c405f81af035206c46cd40bf8162068473c81ab1b6902c605880bf182a39c205fc1a3034e367a058c1a11db502ae46b88d911d6017c47440a397b60e0446e409fa44e24e203bd05b124101d61c393e880b31984336894680af04744dd4051828a4e240a3404982fe0f52021c11107d9002e332800a806b054c03b4023a05e2094343843d0d2247cc2a940118c5e07ba007c6cb0a95003632887b280170df480f400383764552000c0111986003400085a30d5e00443a092cf00061a8435481890022008a001c00f0d5e00042cd874100160eec000859b08de015c001400f8d5e00443a092cf0022003c37d86b70b5a16cc19c825d04220a8c011c0010b220392008c59b0001003e37d80010d5e4a6c2cd8741255a002c1dd846f0d5e1d0402b9285001616b4486890b07862422000c001001b015c2a185950b3a162c5de800e80074ad400585ad12a225941e1893880031abc0008003002202fc091859700d21d048ef8011017e00042cb80030246095c04f86370c4a0034155827119850046000801102be000c35785970495004600080570b2e1bec67b8d0107d23062007c75d19f9000e00080030b2e02c2001c0010b2e03c2000c6b70b5a16bc0018001017e49dca0c800f0022042493c850100e23fc419a8257263a18348d684a70086015c00586b50d5e477c27287410b0a3f3c02c400f800202fc35b800300460cd412b85ad24ee506400785af0c1a4c7435a86af259e1d042c28fcf24c1008e00080bf0006015c94d8049000202fc007941924ee1aa435786a10a22028ca20812e80432d0c93040018006330c0018011257e00842d785b30df6498c85f800b077618d4312847300ae157c6279439199231ac01184e50002218c01a4049917a002c1dd86350c4a11cc2d6943918d624dc48481f711e1008600892bf02be000c010800b077618dc35786250e8211bc05183e701424ba2010c6fb0c6e000c00892bf001600dc31285af0b66498c01082a91f521a145f68cbd1992324c63580230cf61802010c6fb0b5e16cc00180110042498c03a8585257e015c00583bb0b5a16c407b92cf09ca1574095932101561b4c5e48071086a102428a8049018a054462c8c61288e01445f540c59792002c2d68cef18e633e467d8bfb0b6e01462418942804704fc6274021a57e057c00583bb0c5a1ad431b8625180204d407b80230aba0aa405740118042000c02180570016330465e8bcf0022302a010c00d001f000c0058c4f1982302c95c8c2c8007010c02b800b0d5e000c0108051017e49dc0078109235a04c428084e50e8201c42c28bc90c9a0c5402cc75d19e633ac1d68be0801f000c02880bf018a016401080cf068a109c058800b077618d4312847300ae18b435a85851f9e128c2af875d09ca33cc5f08cb318ee090400740cf8006014405f8021019e02c635780b0819f18dc31280c5055649dc00583bb0c6a11cc35b837906d6157c09588110a2d014601080cf0005008600186a90d6a014405f92772832028c2c2802103fe4982051c00b077618d4357874126e222da02cc20f045a316a028c6af065251243a082851801010e0058415082e33ba001c6b500160eec85b86a90c6a18943508003031211cc02180bf068a102c2af80508087002c1dd86a90d42000c0c486fb258e010c028c057001633dc6788c1900222f72021c00300160eec31a86250d521a840c480588007000c31b86250086028c0788051017e09c4155929b06e246bc5ea84ed199d014602180f10b4a015c2d785b30df6498c0e380508147002c1dd804308de028c05f941923ae03c2051c00b0776010c237932100ae18b431b85af0b661bec963926318f60b74051819d01d24ad448140a380ae01441cc8c530475010e35a800b077642dc31a8625008611cc2af40518c5a18dc89e82db18a6096a021c58500160eec02b86370d6e010c05f827113c60a8c051819d0b7216a45d788ff06de04940e78bc901d2193402840a3808602fc13885ef0d6e278c31b8baf049e161435a800b077642dc00180570c5a) (ReplayFast.packedGroup 6 0x39401f812512bd00fe1688922805725bc4ad8971127a258c269843d0f3a156200cc5850062004400c402991ce15b44ae4019800241148f2870b0a0613d428284e509b6145418a86df01521b4435d8bc5022e4efc8818c9506ca0d8c0c180690e020a2c002808b010e08bc2f785c7003217047d1847511fe314c05581e503722f6200fd183013d00760d181a111d9006622492390cae4c22009c7d3002900462af8585005200c428284f5003a01ec000803b027604f400484f50dbe10ac18a80a907be145428284e50026082c7f5820d195a41d42f786fb03da035c061803f06720ccc101847b0a26007c83784a9060602841c984ed27560044452879b10ae05a4172841b0a760f4455787f306a61f343d584bd100a191410e40138002002401d86df08560ddc0a480130032158c09c802b264202bc07380df00e614ea009c001029202a42da813d00121b7c21581c3011207145fc810d10e2004c3a4813700d601c42768385083614ec83787f50fda3cac21687bf214a174c64a88d5016e17f418f82431b7501ee000803b027604f400486df08560c5405484e5012e01ec1058feb041a41d42f786fb03da030c19c83330406144c00f84a90142197400882e5012501ee01d8377029201ec00c8563027200ac99080af01be14ec0e9807380e21fb4039839280f714540e1808900f5025e0748bba8127306c584407b82921d6409b806b0a761fb43c18577090634446d481911b210076018850509ca161401483bb00f6061405c801d01260c54054809706ea0e5444f8220812f0c541ef8feb041a32b42f786fb03da0ce4359849f0f722f8c4cb80bf02f5024e1dd8097003b276c4d5886d10de27744e789a12306193c096843d1096210c0bc87d720d23f3400a845919364e447ab85770126135c26a826b003902e61bb80190ac604e40158149015e4c0c06f853b00e208143f690a5017202dc24182b305720e5c7ad407b800200c428185050b0a00a4385807b1336025c18a86df07be02a472f93bf242a0c340ac93d3192a17bc0f685130f72265c4cc80bf8c86489c425881b100a20bc10e82eb12f501ee000803109ea140c385850500520eec03d80bf012e1b7c21593bf06f2018c55e40bf800200c41dd802900f613d4281870b0a0a488404b86df1cbe045c5e293bf22060d8c7d18c8c812f04444cb4095931e15944c8407b93b626ac4ee8977139e1524913809720764632039d0a5056602da023c57b007500a601880290b0a157c12580468053157c00080310052161438581d7033a139428284f50a0601cc28a83150dbe02a49339215277e0c340fe910300d209fc9e98c95045e07b463e85c1000a144c169847524b20e648c781e480e706740288997161204fc5794051826206aa014c55f005200c41278585008f06740c28001033a0e540238bf1016202fc36f83151cbe4c841ba83af01520c743b98571192a01ec065828a808f06741ca80510ee600e61c3837e8053157c0ce8997000200c427a824f0b0a140c272870b033a489c4278735018a00a436f83151cbe48541d780a9061a440c0178c9527a609fc14585c10a260b4c23a8399016100a600093490e16075c0ce80cf00a201cc19180190dce4efc0a3803f00d2018c014830f242a14ec37186dd0fea025411787870cf600e402383a708721ebc0d78e66818b0004913884d0ed6140c27a870b03ae06740b48197011e095436f8bc51cbe48541b180c50305095691388431f4a41a412a91e9108a2b8212ad227108641a45608af527c22baa127c031049714142af4179887a05e42ab413980324c8409c4249926a15b446f41a18342238c2b288e4847713b482d8a40845b2aac108cc251549083e9018a4483eb49740fa41ff90863e9444f905a83ef44b48c141ab972e159c5d541a9969e15cc4d741a78cc24fb491341998e2640743dd4195958e491c57741358ada0b42096c16d0ef900c62af8031124600044cb80090076136436f842b160a03a65788b07024e2ac201ad0bb203a1c4a018c0010abe00d427b81a700622384096857b062a49bc36f842b124e2494070d22701c2413448e40e190863e942bd80e1070203a403b412d924e0394330812502cd04668268023126500c62af803509ee069c3658009007604b42bd83150dbe04d40d480310232065457990a307be00242b48abf159e114492389fd16023cc442b85f115f5065636584f70dbe04b409a8ab2823313dc01d86cb0dbe002409681350af60c543218119244e212c421884f100a3e9439a812707022ae482d81ab15de4d949238ac682332aac32185690e26038633083df0af6212c421881b1f4a2a949238aaf0dae416c2ed837b09da0864233906e806313dc01d81a915ea2c2401d831507be14540ce8119244e212c421884d0fb641a47e6876b03ee05d40cc819501c222bc5608031087a4e447ab809309ae135430d826904d61c9c3a98807016e0fbc2bb41f78d9613dc01d86df001204b409a8ab48357000436f86cb0bde1c0419f909306420e8c1ec867b197d06a636586df001204b409a81a903562bcc0f7c8bf27d2071e1c08aaa835719840d590a30e4221548248fb9156605d42ab85550c3e4cba0d5c02305a205d455141a98d961b7c096813515ea2c2418a83df0dbe1b2c91381a91096210c0ba87db103641a458582b5216a)) (q (ReplayFast.packedGroup 6 0x28dc51d9111148102e617981a88023165c0084001800208d2041c001010502de00086e28163000419740af8002315a055c00117c9028e00081408143000410a409f800211d204bc00107b1024e00093be8117000482b408980024842043c00109f10206000842a80f70004248407580020cb2039c00124cd01ae000917c80d30004909405b8002486a02cc00123e10146000863e8097000435d403587220c4481391352829007e32193a880270eec22a40118026004448e401d8ad6124a008c013124a0044009801f003a161401a804a809b15a448b404b922e502c4914035a3ba246c8af80350ada236c22188ff070a1d2c03b40358e2a1b5c490401d8aba2462009c013006a2bca009c035003e004c008855d003a012c028885520923ee40268b1b1eba2c52028d0a327d62b3a025c04b10aa41247dc90a3156605d42f9404d82ea0e042f9404ba2c2428c82d8b00803b004c01a801f00221574026805110b2215442e90490e6a00745678f5d15b900768b0857908f6201480c878d0dbe113c4cc800908861c6402c89e513fa2c145808a4504c6191c0fc85f7070a0e9c9e3801d0d021e8c025405980020c1c385837126720cbc0c0852e8097000421584cd0a2a15540b4933913ca0bec1d38bb11e7a3d040ec804a80a3013400986df006a007c008805100022664004842b00b22c045678b050cda15a4833883b06f60e143ff9135007e291440289fd0302191c130851c80b31b5c9ed8ace80a3458458086d71332110c107404d806a007c00980110aba05b42b68051009a1ccc42d9129159d01462b6816d22c2014442d876d070e075c0d940518ada41fc9ec8bb4809b1a5c8b58b4a806b007c00980110aba161401a804d00a201644c88af100121984913884300b6212c40286cd109e1cd40398fcd0c860c4c36f889915aa2aac44a8075147a2bbc1c0864b0e4a2144349853504d609b41a98cad02de2bb403485ef22364f4c1fb8349184e029c17a80c080d300a4915858903d20efc394405b8dae192c5554059806a01442b4812700b2040c4cf8b1922c2110c5578a490e3230d202cd2271096213c402873500b20024366807300b62abc8b0822c80b7210c7d285d30476110c5524059933a01ac0ff922680a3014457880010dbe190c33092271096213c4028735132200243668307085601cc2708a3d20120e449178371030227d428e81f904c217bc57783cf24862bb2028c56900b2265c028800900b6110c566405b8cce1b5c048861d0b76296c5bb90610b7e282a02cc0010dbe43543218661244e212c421884f100a3e9439a805b00121b34183842b00d201cc03a8a3715960e4402c922e80eb45842218a4080e70e1417583c1074617bc19f93d280d3000421584e10dae416c901837b007e44d40c08069088614d40fc92430bde0f3c564406993be07e492185ef079e28fa02dd22710863e9442486df00021c2c4c5898d22c21b0426889950b561b5c82d883725f60dec181897924d63bcc90890f701960de428e842a809b0044009801f009a016c0f78af080b7016c612873720fe01a4589806ba2c22aba034c17524c9016e32182d1209a05d439b907f155e4584552404d80221574009801f006a1b7c0268af1000219843219227034e212c421837b100a3e9483f8991001210ac01f8aef04ce016626f84e103020984017404d80221574009801f0b0a00d40268c250e6e41fc028caff22c22b32026c00105a205a433086df244e069c810884306f61a448348553086e00fc004926f08320e14236802b08ea25e201fc6cd060e07ea01ac03f0ada15d45639161006a489c4218fa522962bba01fc19d070e069c4cb403596e62e841c380318dae2ca2015c991132e190c826898a8053198460d401f8022157410f401d85d20b0200cc4f109b9004e008855d002650bc5798b0500762664330805102da31245b7916b1f9648b2009c03b0026006400e8b731706272c8b88819108900764c8812b00e900664cb8015244e210c7d29301131d00560b68134802700ec02b804d0c86050c02d816d033100462af8013006213d428284e5002200542c28315124e249400c89151246193c0704019830a028c00c875f0492491c32780292342416a00ac0130062140c008801500d200c40088503002600540728915123a008c4914019872a3a447ba8e511db63de43cb90b117fd005600083bb12e2219c49e8869126200644b7922705120624425890511da1f5c00a894b019a41bc25286390896108420280a9262a1b6c64a401992e224f4327896312b6158401a40138002006438580310a0613d42828011077600742c28013062a1b7c21080a90856485409d81fd04fe00ac01f801f124900fe14581ed192a0a1427f865b030e020200fc6df03fa491c06481d306f6007c03b402b92e224f44b1896f1222193c21e915910961f5c00a84591296023c8654013924e01a449380e5002648cc47f866f070a1c8400fc8550e5a007a009c02b126a257c4aa894100264f32015c0590056184c321910f12ad00ae8268119128d007600080310a0613d400c870b0a0a00442c2801d062a1b7c0549267085648548818c95061a4e840fe828b0a2617bc2e0827f08ea0b4c1cc80b1015500764938069003a0494491401980621414008801902d205f4015803f00d325b43308166807f) (ReplayFast.packedGroup 6 0x72402c8c5f073e328a02cc03b00063ea40448009026e06e40e480f103a20a64654807f2642150c36f81cf0d72147419c91ed068e03b416b80590b4903b60768f9502f608c20e7c003011200240dc8fa9026e0a7c366804b063a026a078cfa9001244d4366807f01da4c840838155259e0c94930807501e2169c17e810d044647b20e4c0031f520224004813703720a7c11b878a8163428ca17406b8ae205f403580b10a3902260018089198a01a2044c137198a072400480031f5206e48d18ed901122e620e4c00900063ea40dc91a303aa33145cc8f5901131b347d480ed264249840aa92cf00ea0724044810c839301b429f85a68373000c0e78fe900d1000e0dc88110392000c73b81b903ba002450f83291d0a0e747474003800606e20f4cf4513a23d620e4c1370372072450f8325121e4b3c095926083bb45540dc41c9a4de06e203ac6ab09b201d20dcc1370251056e2c88128826f03bc0dd9426825b0a140f140e9881e03a208cc543228503c6290806a816747bc1eb40a784a60c02045c6df09b20b64040926e81130bd4137865910620aa4053820900dd01de4a9808d11e501462c981b8809b23dc046896280174684005804d1226014447f812d12490146330804d12260e0481587cb00ee0224028891681130134489838101e1013604688ef00161cb402688ff0112245c89488db0722022a044c08d11de002c396808900ee0dec045d135120e45644924089809a23fc0fc866100a30be408c404d83f202344778661070a0bac8b980770ac2013448b81790ce645dc1ff808b123e17bc18a891510162462026d1730ad22472005c82b00a2002c47f87c10c862492005c00b03f20234477827300a220ac3ec8661009a1b5c49081190cc20e4417c891d122e10fc2b48489091a0f7c059919905be17bc0e4404d8e161984815871b27e224742b489170112409c17288e10d01002e005804c81e34fac48e400b83f21e4c33080f1123a48b446d80771226416417c8219001623fa028c05103f212bc330804d01e21c8403b85612256150c1ff844d248e129428e86310351013648e804d01e24fa2028c0510cc2046646d922d12390146330891d1a72246c257891d1056205c028920327b623fc48b82f9019a0c4449093dd178d014604688ef095e247438586610daa1b5c4908097122e4fac2588385122a23fc32c89250c86014204bc57f07fe0be4903817a811b025c42a808c812f0774492408d83f201f617681e90bde07b403e88db070e02342f8905b10ba1cd43308859100a40a425780971292259c3648143067e0ea40ea85790351025e03e88db070e023482d885d0e6a07a42f7864705da406c1d186bd067e050a046c07d11b60e1c0f681e90bde0bb4330808d03de15e404b83a70746075419f81a9028612bc35e8400812f19843db87b50e5a3e949fe90f0811b07b448b407d83da07a42f7864705da0a04330819d0232216442a885d0f1a40644028fb90e6a056c04b81f522ee2194046892b00fa23fc13182c1128204dc0f741f59242025e08c885d0e6a216440288551f721e3440d9269011a1cb404b415b823221543968381012f025c489411983da07a414081f511fe04641c089170afe0be448989210e160c4481386df0be20934461830124e6247c3758525240d04660f681e90bde0bb4330872120b640ac2b0868703de038c0ad811883eb07a42f781ed070a01dc8bb891682b707540ad41ef929245dc4b540978e1624947db9191120e2464183809683db191c48e904d124901f61c8807d04f21b8488d85e907fa08a40178181018e00fc91782df0d4a3e8c87f814283d3191c176821d105620a43968fa503d224740f693da83d307a432382ed043a20a47d2882d0f2a064433081ef070e236c0fa81f992364c0448e41f5922e0be4489892106221b5c2ec41ef8c8e0bb410e882b0e5a2efc0f6c68721e224920f4c64705da08740f688291f4a23fc1c2920310a608643c8866104c60b048b987050d1e1a5424281e900ed07b64148fa511fe1f2c90141e9a0b2245a0f2c72b03e906e62cc8010836f15e42a1924680a309e403e83910cea09842868050813f111404f41b380c2228c0d88e5883570a6402c40a5814a0ac20d4c54302690646330819082b7150c25781348147150c0ad80a2834716142cb859b0b2a04d20d0c1750c861c4c42190691f9a17ca0ccc66116f5064638e882903f10626336872481f703ec7ce41878bde050a0bec6cd0ae2012a0bdd11120b20d64112813b00dd05e61ff911682ef114c182408d8cc20e04046904282df0c940254167801223fa0acc151274905261908096828f043c0da91488287150c9e941419436498c380413f8cee19d479540e18b0e038209cd07f105e1584886413785ce467c9bd408d88a20232068c64526c90236330864704ca11f4176881f01a20e8c34083a7048210740a7808c826b00442d24131836e4ce2096cfb90e5a0af4615412b8dbe1b2c26c804a821b47f40864125807623fa08cd0f105da418a08bc53d088104460ba8e8c821b13b4523410384ea3112074c0df09020dca073c177126204b459540e18b060042067c03b12de255c4a891dd12bd02ae8c480aa81730a9405c82a505e615942b689ac819326bc4de86691391031627082291821030e36f851d0101030617587c8817f))) (q (q (ReplayFast.packedGroup 6 0x662a1905922ee04ec09a82510ec500062bd80010032008c02b8049184a264200cc57b003206140b480010af226bc02f89b2804715ec00c818509f6008c2bd8019030a13ec2c880e11d9e04ac1b18355060e3d6407889b080470d7c0954019803200042c685910b1615e4070857b0ac2000c6d98ee71dd639dc20d85271dc612044d78023136500662bd80e1000600042c685910b1615e42b080610a4e455400c8101022604cc0278da11c1e120427584e7135e26cc4da84f12249013e0c58d97090226bc4d9804f0ecd01868aa82ba8033000c28a852722aa040415d840f00c2062c73080191b2d01862078e991b4200660a8853301d21fca000c1d70af603842bc85910b1a000400c91cb01be3b9c73b852702da3b8c2408ac680330004070857b0ac245540ad4001803215ec0c28001056616342c8858b01c21454602810f22aa18440e681830396018437f807101be069405d8e230eaa05343f882ca803315ec2c6859101c2149c602810f22aa232c30881cb090201f2000c0b50b1a16442bc80e10af6158406a80df000231c429391550576006424081011dc500665298a5514ae05b400c40018af603842c8857901aa037c05a858d0ac205a40c2852722aa301400088cb0c2212045298a5514ae066c51440b58b2215e4070857b01aa02d406fc0df00fb455403e40df9b6636848aa8172816b15e42b080b501be05ac0b68b5f16ba2c441c6800110aa45d454740df8af645540708591244a03842bd8591030a30141c1806080fb3014451402381be12041e58767136a1d6c011849c80bf15e42bd856100be41041688733109a453c40a90c901ca01f44c140e58af6274a03ec5bf12e9017e4da843f0aae1ccc426914f102a43244c289770b7e2752024c57b133100a60d1801500be00a4024857b01160ddc7b7404980be01244cb81a700f901264c88c250e6e262c83f939b132900a600a805f09b214f407280290092049c2b6808b130d01262b089910aea065436b9229132d00a600a805f005215a40c4808b155500a600a805f0a7a039400486cd2226158426c8029032a1b5c33390610e4a28f45558049274d00a600a805f01ca049c014808b154900a600a805f0a7a039400486cd0ca21c4c4258805024e1584085866105da00a481485ef095e16940f081bb184e050a085c08b15610396085801480bf017c04a803b01c90256097809480bf017c48d803b131e2b9c0d3c387099e1a1c914405f80be1984066c9230076265a02fc6d903ce1c6a00ac9fd13fe27ec330805f034e27c426084c5098627bc06689f5004615b400a897305f227e436b864b13da409c1888fa310f9033606689ff13f627cc9eb81b712e5069e28489fc819b07d44fe405f93f600544fe89ff13f6190c0d389f313ea41344f880c50af227e436b81a900be210c7d2882520b615b41bd8973019a4abc83781e103be06ec252887d08cd017e02f89fc834f27fc28a89fb13fa06dc4b981ed0ae6069a0dbc03b11dd03160db905907fe15e406241f590aa1cb402fc815244e27ea00ac9df13fe27d41c289fd0c8600544f486c303ea017c82e85690aca17bc4fc89f122ee27ca00ac01503f225ca00ac9fd13fe005447741f98d9a0bac33289fd13fe0e1447786430e2600ec60d884f0a8617bc39a928f27a507d63618385099d06ee0dd93c483e70e543c5406ba6720604061402d805a00940354083a386020a01cc039113d05de911817706dd071e0e38af483df098c3c68621278d06662b4819883db0e1c4b941e9885e00ba06ac0d5000506fe23286c481fb1c44389868b0d1a18540df835680df10c407e806e82b7056c3b741e3864e420c0f941dd886610c409a41d1800636ca0b7c6cd02dd073e366831d00950726317938282f72be457e817b10862bec1a7871282f72bb47d28661039e264c0bd8381155a0e1451f906903922b2421f93db0ad21a442ad8169274e07420e4cfa526022b8c33081cf132605ec1c08aad070a28fc13c837b101215fc17c8af7100611140e4891e82f7198482d902b15ee1b645718aed27d62b2404bc2f9012e13140bd41d18012247a0e7d22d15d9072655d8af915f610f4913884320d22bf428d8015024e2b8c4c98aad0dbe00241838081099a15640b4922f267228fc8cf89f6837315e40b2c3ff0a8644442528631026901b6036806504ba01bc0b2822682ef09fc017416384b217d20b0c53d02c1042e046892281df45547f1405d82c6042a02cd26f0b4200240f180fd01de4bb43de849b02164af402c859b001207a41cc82b30b223d147b78f2d00ba09147b58de51ae23d9c20d84830675016600492ed0f7a126c08592bd00b2166c2c8876f1e863d54844839b1ef501662cd85a10012078c07e80ef01ae4bb43de849b02164af41bc8059211201148f2822b051a04b65238a3d0ada25e202cc14525d6158436f82d9206201647cd923b075e195464a935108050166447808914e23a0402c8e9304660104122841702a605dc39f84e91a55042e004812c81e33fbc87c810b06d1021e190808681db04ac19282d88133018410b88f880c301849a0408980062d9203ac6a300e901fe0a6809880b32f2c001c003037201640348c3f19a201fc2c8870b19fe06bc44f407f80063ea4044829f00b201a465181b919a20e7c62f405980063ea4044829f026e) (ReplayFast.packedGroup 6 0x1b0458e8ad503322c32021c0a9140900c620086610e1100a625780278af606f40d4400d800e006400683911565003600c8007001a068c01389e505f6013c014802b83463cb41ae81bd259e49b2014c3771e59009e027803b01160e4a006cb310e160c1ca17812b007625c2003c01505da00345848015001a0dec3668af30cc20994323834d00321c740c884510f6a20a42f783a7074648dc340814f067e10fc20e87750286001a006c00d06f6002c0d08af4801b19841bd800d0029007e5cc812903560a9c041401d8a7a444c28586cd24dd004e29e9113026a12bc00940198046266c4cc801d003200ac013801f26d1009e4cc86c30d82260200cc0270a8e00744cc897f0d86064c04a81a30031009e36c8079131d007e4218fa5131e4c044c8401d803a007c4c3401d803a009c38583070256010a00ec999003a057c02b40278046009c014801d233900a6013870b034603b48ce402786e2236c0d180270ac200042c0847b0062005417689990ca2236c913884b10861e34834802915ea271426992952176154c0b4861f0c320a3c34c8c1b031a10743b381d0805300a44cc403191b600042b0899900ae048c913402786e2005417688db060e1c2c0d186cd1332009c00e80570cc21a6425785a50dca1bf405080ab067204a414e926c804f0dc400a82ed1332236c38580ed0a8e00c409a84c1095e009c34c92270c36194a013c999134a2adc28d89aa803f236c4cc8991024e266a00ec9990056015a00cc6cb01dd005e00b801d002a005c092801d05f6008c17681a30af61b7c5238167007e06040618f371e86007c13385690031007689a8166802f009c0b38017148a016c17d88ff0046068c913803b011600740608f2c80b7016c47f402791fe068c2f1808b0075005e183870b11fe005c2f1812b0075005e522802306f60c1c385922710863e94816905b27d21b645208a3b24a6005c51c401f8ba64974911816704fa0c342bd801f264a322410382570c1a06d40ee401f8d9a078c0a140178046190c360870f10863e9442485610a2a1c143858a3d0ad2134451b80190b561b5c82d883706f60c0c01380170be205ec36f85430dd614bc26f84e1030205da00bc6c11092134436b87050b5620dc2b4884b100a206c3eb86430cc2007c10e85d7107203ac11c81eb04361e143c4909f0fca1f4498b801723b210f42458459282e1d1a013c37b0ba6008c13e81670d9a44d40f18015030e505a00cca370a2a290405f905922ee00640b2822503be01ba00ec8430046009c7d28643104a4fa483f86d506f6497424b81670a2a25e451e801d017d009e4218fa5025a009c38b86d7147a4fac5208097146d009e4218fa5004640b41bd812d03ca009c92e80c302cd01d626181ba8093157408b40378d6201d201ac0371175008e4cb802315b62c14583803512460124014405b805a00ea01acab1019a265c5788b05001605d407e884320d23f342f9837b006a2c1a024c03b005a0022011c023033a265a011c4e5160a008c024802b023901264e08b0513b6146c4e54023960a1394067892309ca4b3c2bd8009023a2c148b8884f0e6a008c0de81a9095e0dec0d1884b0fae150c28a8049067e1bec1a38349074a0e8c2c7876303b6076405a864f08b6084c45881290266023c08d93971191012600486cd028604ec2bd81a90a8613942a681c50252034c93680b307420482011c009023a2c148b8884f0e6a068c36685430dbe145436084e5006a3d646688f77009207542d1805b074e0e947b98e4f004609140a980eb083600cc0c7933d0c9e122c464404999a21b342a186df0af606a40248143013604ec2a6404989ca0d1c1a49449039e163c2148048806b068c00485430af62c141c08035035202441a3834915e21d8c05c409180121b3436f809b156200b463c40358702002458281e101222ac457880350173309456640b5960a2cec6128b32813f032c0f440798d96068c29e80ee806301e44c58031013e210c7d2903d131d027e05a903d013e215205ad0c9137d00c605a8fc1006102d603c898b016a190c82689bc816b01e4018898b207a216442a881b209202d487385ef213a032205ac079131640f442a872d013f4124864909d138d01e64e28031131601e44ea8fc1131627142c080b90d9e15744ec81c107ca3e5a03cc6bf0c860b244e74031931601e401889cf0f3a427203cc03109ca262c81e8855209242744d2903d10aa1cb442c88050fb61f5c2b7864309621d0c15a87fb01a20f841f1824708c643241e485070bf900c603c89c4805700ac05a809f13924fbc0188ad4813f02d44ca898d0dae16ac38286c109a245c442588491086206c41b90691f4a0c0c82d920306f6227c4bc867704f20dbc0b491d90ab2262421b84c1013e04e44cb8655118902d68bb9161016a17bc2578c831096204c4028179003e26e44e98fff134d037601d851b11e901b61bb808106f101ae0368872805b01ac36f802c81ab415417140c58cca07ba052c0a51cee36cc0d68eec814b2f9c0cf402f8cb244bc052802e8017249449389230c86002a05dc30b061215c41d783cc805b1c2c1b8802c816b03140dc40a994064134500407d81ba0742038c54300750186098913480bb0ca402e405f8a8e1b2c2bd9113062a170c10580a8809f023447d40499eee3dc4011c4e91c9d)) (q (ReplayFast.packedGroup 6 0x163400e819d001200ec0e986cd0652050c9678155000e444c18a805f098a10b2009c013001e0132009d155000900460029155000a4b3c002800d00120c94366803b008e003c00081a30a7a444c0248135037e2f7c095400f801a000400281a30b4616842c8815d00ba007402c90070076078436f8037028614b40b7806d05064b3c09b86270c72231c02f90810401003600080050346003c2d0859102ba007402c9007033a00ec0f086df006e14b404092cf020e04dc006911300be4204056802f0176058c2e1400f800a00840d18001198a001400e800900764b3c083800e8003000401d84da8003001408481a3000205848aa926f259e05540a3819d0d9a444c09a800f0dbe022c18a86270c761acc45c800d00220cc419481430a9a0aaa008c06b055a03fc2e1400f82aa052400740058022051c0088015037a006c0d18011002a00ec28a80130b42168c00c829f0546001409b8e4f1eee3dcc7808f371bd600cc0a6841b047e03ac04e400580360044009801905320a7c00280150012005c01d86df03460b64366808f0b2216842d181d5021a071c0588745244e000c42681c9052e0b7c3b58141032e0c240ba807301f62a9200cc01b000a004400980150012005c0ef803b0b22068c7ac810d003201d464b4019800a004400980150012005c0d1803b05b2071c00c80b0803700140088013002a002400b81a300760b640ce85910b464d1c1bb80071eb2021408681c7016241bc00cc11104221c2200bc19d00c2052c1838115000e0dba00ac01100261644602801c802700440d18147007a00440a380052562164400e803b002a1b7c01f813d03460b640ab85a106ee004c08f80170a5a137c08140138022051c00292b10b22007401d80150dbe00fc0d182d9033a1dbc18985a10b4607540448a710fbe08cc749810d038e02c415980130c12114c0fb87551a5605c43b0807e802f00440a380052562164400e803b002a1b7c01f837703460b640ce876f0d9a055c2d085a3023e14b400d81431fd621cc19384a1089e041417f82b3002702245388233136e3ec43044011800a068c009801709f6007c008904523ca00949a08019227a0d8487691070052009c087808b00f60cdc04f40258026301400b401f802e004c00084da802f068c009801d0b1a0aec0028b990252000400b814b23260d6c021926d0cf61c2c40080b71161005e00981a30071004e0d180130006070c009c017004a00ec0048047002604f49b981a31732421493693ab00620a8c0e982d90166145417b801f05aa00ac01680350742034a01ac1a300761454009801705b202cc01280050012011c038813d26e62e6484280310546074c9d582f7003e0b54936802b005a04cc0a891b10df6309c4588423179a046a016d3631c463b7411e8053029a00d2015c0db00f9009601d80470012004c01692cd0061005e01d851500121b34023819d000a068c09493411cb2228c00b870b02fe0c1c1b8854f00e6029c0e688cb01b2104424383730fe614e40a681511c45005e0d19341025200ec1bb801305b21b7c25781c50276433408680b1008a0b942a682f507d6130c012889c800b012c07c81a30b46163407980190252071402580f90346168c9a0800506ee03fc07990cd008a0432002c1a30096168c2c680f301f2006400486cd0b3a00ec7f18515033a228c02080ff11f239640e693410252132406b806500ce1c2c04c830706c20d7400b807305be1b7c14b88cb000a48ec0f88411090e0dcc37d80bd0fe627843aa8055048e05640904019803200ac008404b80c6012c2c881e120f60072025c04d0096018c0d1907b0251012e03180f50096013400e80010289012e07a804b009b011c0d4803a8097018c83d404381ee0a7c0538378803f04a400f80ae807300e40f94031833a001c9a2402b83664d02014c4db232500460c28010804b0fdc88d401d803a002c008915525da055c3de849b0b361dba00ec011004a055c00e86cd0125007600c8015003a249a012cfe90e1600640128cd518860e1c07340258022006401281af035a04dc5fa40258022006461981b1026e2fa2008c01900221c2c1ca8bf080230464012801900220292012d1550049009e05185a4804b01a40d18129001500762b6891c801f1b7c2a083150d96003c00e9113210206a422087630c164a2a00ec6df0a8204ac18a800f0f423cac2168283099206a200ac15700b1004e2bd81a8801b001c3668019001a068c1bb85470016011c01d8315003a0b6426c86df2102107c65b801305f62794791400d800e006400686cd0346002c1bb8547008e00ec18a801d0dbe0b6426c9081198a004e09f86cd02fa012c0438025018e09ec06a93a0801b001c00682fb00160ddc08681a10c063c8a006c2fb000e28d4175810d06ee3c8a003c019001a001c1c9870306f6005c33282eb00261b0408e936922fe133c071884b002a1a3c80c80c516c61e64925907327cd004e00b83070e160bec009812b00760134493808d01b9004e175802b00ed001e00c8391001a001c009803b1225004e1c8837b0af600a4013803108860be426184c515462abc32f80510c861b342d18c27028617bc33e882b10521f543968fa5276e416c58e8013165500c6013805100520e442d18031003a07144898377037e287a018c6430086190c01882ed0d0e) (ReplayFast.packedGroup 0 0x16008c0d1800100060044007800d000200140d180130b3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28418 : (runProg 6 (evenMask 217) (s28418,get4 s28418 0) p28418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h64 h75 h78 h91 h96 h109 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s28418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z891,Z5104,Z891,Z891⟩,⟨(R Z1813 u67 67),Z6106,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2692 u60 60),Z7055,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4306 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1076,Z1076⟩,⟨Z1984,Z6418,Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R Z7339 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z384,(R Z4773 u78 78),Z384,Z384⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5501 u27 27) u91 91) u126 126),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2177,(R Z6694 u46 46),Z2177,Z2177⟩,⟨(R u124 Z3102 124),(R Z7535 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z639,Z4942,Z639,Z639⟩,⟨(R u32 Z1557 32),(R Z5791 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6864,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3496,Z7800,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u27 27),(R (R Z5189 u120 120) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),Z6234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7077,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z257,(R (R Z4350 u27 27) u91 91),Z257,Z257⟩,⟨Z1117,(R (R Z5414 u120 120) u127 127),Z1117,Z1117⟩,⟨Z2022,(R Z6478 u46 46),Z2022,Z2022⟩,⟨(R u121 Z2932 121),Z7399,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z461,(R (R (R Z4808 u27 27) u78 78) u91 91),Z461,Z461⟩,⟨Z1317,(R Z5555 u120 120),Z1317,Z1317⟩,⟨(R u75 Z2225 75),(R Z6738 u30 30),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3235 u64 64),Z7641,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z708,(R Z4978 u127 127),Z708,Z708⟩,⟨(R u32 Z1623 32),(R (R Z5828 u109 109) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6928 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3585,Z7846,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5217 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6282,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),(R Z7131 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,(R Z4574 u120 120),Z315,Z315⟩,⟨Z1153,(R (R (R Z5453 u27 27) u91 91) u127 127),Z1153,Z1153⟩,⟨(R u112 Z2058 112),(R Z6550 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2952 57),Z7439,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4851 u78 78) u109 109),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u32 Z1405 32),(R Z5697 u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2271 124),(R Z6775 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3357,Z7679,Z3357,Z3357⟩⟩,⟨⟨Z739,(R Z5025 u120 120),Z739,Z739⟩,⟨Z1724,Z5958,Z1724,Z1724⟩,⟨Z2598,Z6957,Z2598,Z2598⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1023,(R Z5277 u109 109),Z1023,Z1023⟩,⟨Z1959,Z6338,Z1959,Z1959⟩,⟨(R u53 Z2808 53),(R Z7163 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4740 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z6618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),Z7469,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z5739 u120 120),Z1481,Z1481⟩,⟨Z2401,(R Z6829 u30 30),Z2401,Z2401⟩,⟨Z3415,(R Z7743 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u112 Z793 112),Z5063,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1770,Z6018,Z1770,Z1770⟩,⟨Z2648,Z6990,Z2648,Z2648⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R Z5147 u127 127),Z901,Z901⟩,⟨(R Z1817 u67 67),Z6126,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u124 Z2706 124),Z7059,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4326 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1095,(R (R (R Z5325 u27 27) u91 91) u126 126),Z1095,Z1095⟩,⟨Z1998,(R Z6434 u46 46),Z1998,Z1998⟩,⟨(R u57 Z2916 57),(R Z7356 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4787 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5508 u27 27) u91 91) u126 126) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z6717,Z2183,Z2183⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7567,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4954 u27 27) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1567,(R Z5803 u120 120),Z1567,Z1567⟩,⟨(R u112 Z2485 112),(R Z6874 u46 46),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3506,Z7806,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z5197,Z956,Z956⟩,⟨(R u68 Z1857 68),Z6246,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z7083,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4363 u27 27) u91 91) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1124,(R (R Z5422 u27 27) u91 91),Z1124,Z1124⟩,⟨Z2027,Z6498,Z2027,Z2027⟩,⟨(R u121 Z2936 121),(R Z7407 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z470,(R Z4814 u78 78),Z470,Z470⟩,⟨Z1326,(R (R Z5564 u109 109) u126 126),Z1326,Z1326⟩,⟨(R u75 Z2234 75),Z6743,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3325,(R Z7646 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z715,(R Z5000 u126 126),Z715,Z715⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5834 u109 109) u120 120) u127 127),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6936 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z5231 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6298,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R Z7135 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z322,(R (R Z4635 u109 109) u120 120),Z322,Z322⟩,⟨Z1160,(R (R Z5458 u27 27) u91 91),Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R Z6562 u30 30),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7445 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4857 u78 78) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),Z5708,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2281 112),Z6781,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3375,Z7700,Z3375,Z3375⟩⟩,⟨⟨Z745,(R Z5031 u109 109),Z745,Z745⟩,⟨Z1736,Z5978,Z1736,Z1736⟩,⟨Z2607,Z6966,Z2607,Z2607⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4047 u78 78) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R (R Z5288 u109 109) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z7294,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4747 u78 78) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R (R (R Z5479 u27 27) u91 91) u126 126),Z1186,Z1186⟩,⟨Z2151,(R Z6638 u46 46),Z2151,Z2151⟩,⟨(R u124 Z3086 124),Z7476,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z599,(R (R Z4893 u78 78) u127 127),Z599,Z599⟩,⟨Z1496,(R (R Z5749 u120 120) u127 127),Z1496,Z1496⟩,⟨Z2415,Z6836,Z2415,Z2415⟩,⟨Z3441,(R Z7756 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5073 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6040,Z1788,Z1788⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,(R Z5163 u126 126),Z913,Z913⟩,⟨(R u4 Z1827 4),Z6138,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z7065,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z236,(R (R Z4333 u27 27) u91 91),Z236,Z236⟩,⟨(R Z1102 u30 30),(R Z5369 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2007,(R Z6453 u30 30),Z2007,Z2007⟩,⟨(R u57 Z2921 57),Z7367,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4798 u78 78) u127 127),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1282 u91 91),(R Z5534 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2187,(R Z6721 u30 30),Z2187,Z2187⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7578 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z663,(R (R (R Z4958 u27 27) u91 91) u109 109),Z663,Z663⟩,⟨Z1593,(R Z5810 u127 127),Z1593,Z1593⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6891 u30 30),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3536,(R Z7819 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z968 u67 67) u91 91),(R Z5206 u126 126),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u68 Z1863 68),Z6258,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z7093,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4497 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1128,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1128,Z1128⟩,⟨Z2033,(R Z6518 u46 46),Z2033,Z2033⟩,⟨(R u121 Z2940 121),(R Z7424 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4825 u78 78) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1331,(R (R Z5586 u126 126) u127 127),Z1331,Z1331⟩,⟨(R (R Z2263 u48 48) u60 60),Z6765,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3335,(R Z7650 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z725,Z5007,Z725,Z725⟩,⟨(R u65 Z1694 65),(R (R Z5859 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6941,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z5258,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,(R Z6312 u30 30),Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z7142,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z329 u67 67),(R Z4689 u127 127),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1164,(R (R (R Z5463 u27 27) u91 91) u127 127),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z6588 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),(R Z7450 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4864 u78 78) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u30 30),Z5719,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3382,(R Z7719 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u75 Z749 75),Z5042,(R u75 Z749 75),(R u75 Z749 75)⟩,⟨Z1749,(R Z5992 u30 30),Z1749,Z1749⟩,⟨Z2611,Z6973,Z2611,Z2611⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z4126,Z175,Z175⟩,⟨(R u117 Z1056 117),(R Z5303 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z6374,Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z7298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4756 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1202 32),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2161 u46 46),(R Z6658 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7501,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z606,(R (R (R Z4903 u78 78) u126 126) u127 127),Z606,Z606⟩,⟨Z1531,(R Z5760 u127 127),Z1531,Z1531⟩,⟨Z2419,(R (R Z6844 u30 30) u46 46),Z2419,Z2419⟩,⟨Z3471,(R Z7772 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5091 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,(R Z6062 u30 30),Z1793,Z1793⟩,⟨Z2667,Z7010,Z2667,Z2667⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5171 u109 109) u127 127),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z6154 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z7071,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z249,(R (R (R Z4339 u27 27) u91 91) u109 109),Z249,Z249⟩,⟨Z1110,Z5384,Z1110,Z1110⟩,⟨Z2012,Z6462,Z2012,Z2012⟩,⟨(R u57 Z2928 57),(R Z7388 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,(R (R (R Z4803 u27 27) u78 78) u91 91),Z440,Z440⟩,⟨(R Z1311 u30 30),(R Z5547 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2200,Z6734,Z2200,Z2200⟩,⟨Z3231,Z7637,Z3231,Z3231⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4964 u27 27) u91 91) u126 126),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5823 u109 109),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u112 Z2495 112),Z6898,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3566,(R Z7833 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3839,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5212 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6270,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z7123,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z303,(R Z4549 u127 127),Z303,Z303⟩,⟨Z1137,(R (R (R Z5446 u27 27) u91 91) u109 109),Z1137,Z1137⟩,⟨Z2046,(R Z6538 u30 30),Z2046,Z2046⟩,⟨(R u121 Z2944 121),(R Z7430 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u75 Z523 75),(R (R Z4845 u78 78) u120 120),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1338,(R Z5679 u127 127),Z1338,Z1338⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6769 u30 30),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3351,Z7657,Z3351,Z3351⟩⟩,⟨⟨Z735,(R Z5017 u120 120),Z735,Z735⟩,⟨Z1706,(R (R Z5868 u126 126) u127 127),Z1706,Z1706⟩,⟨Z2580,Z6948,Z2580,Z2580⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5269 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),Z6326,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2789 117),Z7155,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4735 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z5468 u27 27) u91 91),Z1176,Z1176⟩,⟨(R u121 Z2112 121),Z6602,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3011 57),(R Z7457 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R (R Z4874 u78 78) u126 126),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨Z1473,(R Z5726 u109 109),Z1473,Z1473⟩,⟨(R Z2320 u46 46),Z6791,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,(R (R Z7737 u30 30) u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u32 Z770 32),(R Z5050 u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2635,(R Z6982 u30 30),Z2635,Z2635⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4251 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),(R (R Z5309 u120 120) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z6394,Z1976,Z1976⟩,⟨(R (R Z2857 u120 120) u127 127),Z7304,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4764 u78 78) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5495 u27 27) u91 91) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2171,Z6678,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7508 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z619,(R (R Z4922 u27 27) u91 91),Z619,Z619⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5778 u127 127),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u112 Z2432 112),Z6851,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,Z7788,Z3489,Z3489⟩⟩,⟨⟨Z885,(R (R Z5097 u27 27) u91 91),Z885,Z885⟩,⟨Z1802,Z6078,Z1802,Z1802⟩,⟨Z2678,(R Z7023 u46 46),Z2678,Z2678⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5107 u109 109),Z895,Z895⟩,⟨(R Z1814 u67 67),Z6110,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u124 Z2694 124),Z7056,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4314 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1077,(R (R Z5321 u27 27) u91 91),Z1077,Z1077⟩,⟨Z1986,Z6422,Z1986,Z1986⟩,⟨(R Z2884 u64 64),(R Z7343 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4780 u78 78) u120 120),Z387,Z387⟩,⟨Z1235,(R (R (R Z5502 u27 27) u91 91) u127 127),Z1235,Z1235⟩,⟨Z2179,Z6702,Z2179,Z2179⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7549,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4948 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1561 32),(R (R Z5792 u109 109) u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 Z2481 112),(R Z6865 u46 46),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z944,(R (R Z5192 u126 126) u127 127),Z944,Z944⟩,⟨(R u68 Z1851 68),Z6236,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z7078 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z258,(R (R (R Z4354 u27 27) u91 91) u120 120),Z258,Z258⟩,⟨Z1119,(R (R Z5419 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2024,(R Z6480 u46 46),Z2024,Z2024⟩,⟨(R u121 Z2933 121),Z7400,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z462,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z462,Z462⟩,⟨Z1319,(R Z5557 u126 126),Z1319,Z1319⟩,⟨(R u75 Z2228 75),Z6739,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3237,(R Z7643 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z709,Z4993,Z709,Z709⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5830 u109 109) u126 126),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6929,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6284,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R Z7132 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,(R Z4582 u126 126),Z316,Z316⟩,⟨Z1154,(R (R Z5454 u27 27) u91 91),Z1154,Z1154⟩,⟨(R u112 Z2061 112),(R (R Z6554 u30 30) u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2953 57),(R Z7440 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u91 91),(R Z4853 u78 78),(R (R u75 (R Z543 u67 67) 75) u91 91),(R (R u75 (R Z543 u67 67) 75) u91 91)⟩,⟨(R u32 Z1406 32),(R Z5701 u127 127),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6776,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3359,(R Z7682 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u75 Z742 75),(R Z5027 u126 126),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨Z2600,Z6960,Z2600,Z2600⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4003 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z5281 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1961,Z6340,Z1961,Z1961⟩,⟨(R u53 Z2809 53),(R Z7167 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4742 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R (R Z5475 u27 27) u91 91),Z1181,Z1181⟩,⟨(R Z2131 u109 109),Z6622,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7470 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1485,(R Z5742 u127 127),Z1485,Z1485⟩,⟨Z2412,Z6833,Z2412,Z2412⟩,⟨Z3417,(R (R Z7744 u30 30) u46 46),Z3417,Z3417⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5065 u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1776,Z6022,Z1776,Z1776⟩,⟨Z2649,(R Z6996 u30 30),Z2649,Z2649⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z903,(R Z5153 u120 120),Z903,Z903⟩,⟨Z1818,(R Z6130 u30 30),Z1818,Z1818⟩,⟨(R u124 Z2707 124),Z7062,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4327 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5326 u27 27) u91 91) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2000,Z6438,Z2000,Z2000⟩,⟨(R u57 Z2917 57),(R Z7357 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4789 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5531 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2184,Z6718,Z2184,Z2184⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7568 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z653,(R (R Z4955 u27 27) u91 91),Z653,Z653⟩,⟨Z1568,(R Z5806 u127 127),Z1568,Z1568⟩,⟨(R u128 (R u112 Z2486 112) 128),(R Z6878 u46 46),(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3527,Z7809,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u91 91),Z5198,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u68 Z1859 68),Z6250,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7084,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4365 u27 27) u91 91) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1125,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1125,Z1125⟩,⟨Z2028,Z6502,Z2028,Z2028⟩,⟨(R u121 Z2937 121),Z7411,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z476,(R Z4815 u78 78),Z476,Z476⟩,⟨Z1328,(R (R Z5565 u109 109) u127 127),Z1328,Z1328⟩,⟨(R u75 Z2235 75),(R Z6744 u46 46),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3327,(R Z7647 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z719,(R Z5001 u127 127),Z719,Z719⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5837 u109 109) u126 126) u127 127),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6937,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3877,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R Z5234 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6302,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z7139,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z323,(R (R Z4642 u109 109) u126 126),Z323,Z323⟩,⟨Z1161,(R (R Z5459 u27 27) u91 91),Z1161,Z1161⟩,⟨(R Z2079 u120 120),Z6570,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7447 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4858 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5715 u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u124 Z2284 124),Z6782,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3376,(R Z7701 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z746,(R (R Z5032 u109 109) u120 120),Z746,Z746⟩,⟨Z1738,Z5982,Z1738,Z1738⟩,⟨Z2608,(R Z6967 u46 46),Z2608,Z2608⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4062 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R (R Z5290 u109 109) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z6362 u30 30),Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z7295,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4749 u78 78) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z5480 u27 27) u91 91) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2152,Z6642,Z2152,Z2152⟩,⟨(R u124 Z3087 124),(R Z7479 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z602,(R (R Z4896 u78 78) u126 126),Z602,Z602⟩,⟨Z1497,(R (R Z5752 u126 126) u127 127),Z1497,Z1497⟩,⟨Z2416,(R Z6839 u30 30),Z2416,Z2416⟩,⟨Z3456,(R (R Z7759 u30 30) u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z825 1),(R Z5087 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1789,Z6042,Z1789,Z1789⟩,⟨Z2663,(R Z7005 u46 46),Z2663,Z2663⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R Z5164 u127 127),Z914,Z914⟩,⟨(R u4 Z1828 4),Z6142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z7066,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z237,(R (R Z4334 u27 27) u91 91),Z237,Z237⟩,⟨Z1104,(R Z5372 u127 127),Z1104,Z1104⟩,⟨Z2008,(R Z6454 u30 30),Z2008,Z2008⟩,⟨(R u57 Z2922 57),(R Z7373 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1288,(R Z5538 u120 120),Z1288,Z1288⟩,⟨Z2188,Z6725,Z2188,Z2188⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7586,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4960 u27 27) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5812 u120 120) u126 126),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u112 Z2491 112),Z6894,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3538,(R Z7823 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5207 u127 127),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u68 Z1864 68),Z6260,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7108 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z4498 u120 120),Z281,Z281⟩,⟨Z1129,(R (R (R Z5429 u27 27) u91 91) u126 126),Z1129,Z1129⟩,⟨Z2036,Z6522,Z2036,Z2036⟩,⟨(R u121 Z2941 121),Z7425,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4838 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1335,(R Z5659 u120 120),Z1335,Z1335⟩,⟨(R Z2264 u48 48),Z6766,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩,⟨⟨(R Z728 u11 11),(R Z5010 u126 126),(R Z728 u11 11),(R Z728 u11 11)⟩,⟨(R u65 Z1698 65),(R (R Z5862 u126 126) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6942 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z5260 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6316,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z7147,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u67 67),(R Z4694 u120 120),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1165,(R (R Z5464 u27 27) u91 91),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2982 121),(R Z7451 u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4867 u78 78) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u30 30),Z5720,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),Z6788,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,(R Z7723 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z755,(R Z5043 u120 120),Z755,Z755⟩,⟨Z1752,Z5994,Z1752,Z1752⟩,⟨Z2613,Z6975,Z2613,Z2613⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4130 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R Z5305 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z6382,Z1973,Z1973⟩,⟨(R u117 Z2844 117),Z7301,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4758 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1205,(R (R (R (R Z5486 u27 27) u91 91) u109 109) u126 126),Z1205,Z1205⟩,⟨Z2164,Z6662,Z2164,Z2164⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7502 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z608,(R (R Z4906 u27 27) u91 91),Z608,Z608⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5764 u109 109) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2420,(R Z6845 u30 30),Z2420,Z2420⟩,⟨Z3472,(R Z7783 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z859,(R (R Z5093 u27 27) u91 91),Z859,Z859⟩,⟨Z1796,(R Z6064 u30 30),Z1796,Z1796⟩,⟨Z2669,Z7013,Z2669,Z2669⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z5182 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z6156 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7072 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z250,(R (R Z4345 u27 27) u91 91),Z250,Z250⟩,⟨Z1113,(R Z5386 u120 120),Z1113,Z1113⟩,⟨Z2013,Z6466,Z2013,Z2013⟩,⟨(R u57 Z2929 57),(R Z7392 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z452,(R (R (R Z4804 u27 27) u78 78) u91 91),Z452,Z452⟩,⟨(R Z1313 u30 30),(R Z5549 u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2215 u11 11),Z6735,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z3232 u64 64),Z7638,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4965 u27 27) u91 91) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R (R Z5824 u109 109) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6917,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5213 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z6274,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2750 117),(R Z7124 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,(R Z4551 u127 127),Z304,Z304⟩,⟨Z1146,(R (R Z5448 u27 27) u91 91),Z1146,Z1146⟩,⟨(R Z2052 u48 48),(R Z6542 u30 30),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2945 121),Z7431,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u75 Z526 75),(R (R Z4847 u78 78) u126 126),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1339,(R (R Z5683 u109 109) u120 120),Z1339,Z1339⟩,⟨(R (R Z2268 u48 48) u60 60),Z6770,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3352,(R Z7663 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u75 Z736 75),(R Z5020 u127 127),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨Z1712,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1712,Z1712⟩,⟨Z2581,(R Z6949 u30 30),Z2581,Z2581⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z5273 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1950 u46 46),Z6330,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7158,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2117 121),Z6606,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3013 57),Z7458,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R (R Z4875 u78 78) u127 127),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨Z1474,(R (R Z5728 u109 109) u120 120),Z1474,Z1474⟩,⟨Z2321,Z6801,Z2321,Z2321⟩,⟨Z3390,(R Z7738 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z5053 u120 120) u127 127),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨Z2639,Z6985,Z2639,Z2639⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4254 u27 27) u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1065 117),(R (R Z5312 u126 126) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨Z2878,Z7305,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4766 u78 78) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5497 u27 27) u91 91) u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2173,Z6682,Z2173,Z2173⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7510,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨Z1553,(R Z5782 u127 127),Z1553,Z1553⟩,⟨(R u112 Z2434 112),(R Z6852 u46 46),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3491,(R Z7791 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z887,(R (R (R Z5098 u27 27) u91 91) u120 120),Z887,Z887⟩,⟨Z1803,Z6082,Z1803,Z1803⟩,⟨Z2679,(R Z7027 u46 46),Z2679,Z2679⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5114 u127 127),Z897,Z897⟩,⟨(R Z1815 u67 67),Z6118,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u124 Z2700 124),Z7057,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4321 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1082,(R (R Z5322 u27 27) u91 91),Z1082,Z1082⟩,⟨Z1992,Z6426,Z1992,Z1992⟩,⟨(R Z2885 u64 64),(R Z7349 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4783 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5504 u27 27) u91 91) u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7558,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4951 u127 127),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R (R Z5794 u109 109) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6869,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3500,(R Z7804 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z947,(R (R Z5193 u27 27) u91 91),Z947,Z947⟩,⟨(R u68 Z1853 68),Z6238,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z7079,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z264,(R (R (R Z4361 u27 27) u91 91) u126 126),Z264,Z264⟩,⟨Z1121,(R (R Z5420 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2025,Z6482,Z2025,Z2025⟩,⟨(R u121 Z2934 121),Z7405,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),Z464,Z464⟩,⟨Z1320,(R Z5558 u127 127),Z1320,Z1320⟩,⟨(R u75 Z2230 75),Z6740,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3317,(R Z7644 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z713,(R Z4994 u109 109),Z713,Z713⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5831 u109 109) u127 127),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u112 Z2502 112),Z6933,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5220 u27 27) u91 91) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z6286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z317,(R Z4614 u126 126),Z317,Z317⟩,⟨Z1157,(R (R Z5455 u27 27) u91 91),Z1157,Z1157⟩,⟨(R u112 Z2065 112),(R (R Z6556 u30 30) u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2954 57),Z7441,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u91 91),(R Z4854 u78 78),(R (R u75 (R Z544 u67 67) 75) u91 91),(R (R u75 (R Z544 u67 67) 75) u91 91)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5704 u120 120) u127 127),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u124 Z2276 124),Z6777,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3372,(R (R Z7693 u30 30) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u75 Z743 75),(R Z5028 u127 127),(R u75 Z743 75),(R u75 Z743 75)⟩,⟨Z1734,Z5970,Z1734,Z1734⟩,⟨Z2601,(R Z6961 u30 30),Z2601,Z2601⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4007 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z5283 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z6342,Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R Z7168 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4743 u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R (R Z5476 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2136,Z6630,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7474,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4890 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1490,(R Z5746 u127 127),Z1490,Z1490⟩,⟨Z2413,Z6834,Z2413,Z2413⟩,⟨Z3418,(R Z7754 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z811,(R Z5071 u126 126),Z811,Z811⟩,⟨Z1782,Z6030,Z1782,Z1782⟩,⟨Z2658,(R (R Z6997 u30 30) u46 46),Z2658,Z2658⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R Z5156 u127 127),Z908,Z908⟩,⟨(R u4 Z1822 4),(R Z6132 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),Z7063,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z225,(R (R Z4329 u27 27) u91 91),Z225,Z225⟩,⟨(R Z1098 u30 30),Z5364,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2001,Z6442,Z2001,Z2001⟩,⟨(R u57 Z2918 57),(R (R Z7358 u30 30) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5532,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6719,Z2185,Z2185⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7574 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4956 u27 27) u91 91),Z654,Z654⟩,⟨Z1573,(R Z5807 u120 120),Z1573,Z1573⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z6879 u46 46),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3531,Z7810,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u67 67),(R Z5200 u109 109),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u68 Z1860 68),(R Z6254 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z7087,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,(R (R (R Z4366 u27 27) u91 91) u127 127),Z277,Z277⟩,⟨Z1126,(R (R Z5425 u27 27) u91 91),Z1126,Z1126⟩,⟨Z2029,Z6506,Z2029,Z2029⟩,⟨(R u121 Z2938 121),(R Z7419 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z482,(R Z4817 u78 78),Z482,Z482⟩,⟨Z1329,Z5572,Z1329,Z1329⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z3331,(R (R Z7648 u30 30) u46 46),Z3331,Z3331⟩⟩,⟨⟨Z720,Z5003,Z720,Z720⟩,⟨(R u1 Z1663 1),(R Z5855 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6939,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3878,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),(R Z5256 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z6306,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z7140,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z327,(R (R Z4647 u109 109) u127 127),Z327,Z327⟩,⟨Z1162,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1162,Z1162⟩,⟨Z2083,Z6582,Z2083,Z2083⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7448 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4862 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z5716 u127 127),Z1447,Z1447⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z6783 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3378,Z7702,Z3378,Z3378⟩⟩,⟨⟨Z747,(R (R Z5034 u109 109) u126 126),Z747,Z747⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨Z2609,Z6971,Z2609,Z2609⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4117 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R (R Z5291 u109 109) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,Z6366,Z1970,Z1970⟩,⟨(R u53 Z2820 53),Z7296,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4750 u78 78) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1197 32),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2157 u46 46),Z6646,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3088 124),(R Z7483 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z603,(R (R (R Z4899 u78 78) u120 120) u126 126),Z603,Z603⟩,⟨Z1498,Z5756,Z1498,Z1498⟩,⟨Z2417,(R Z6842 u30 30),Z2417,Z2417⟩,⟨Z3465,(R Z7760 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5088 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6050,Z1790,Z1790⟩,⟨Z2665,Z7006,Z2665,Z2665⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5168 u109 109) u120 120),Z915,Z915⟩,⟨(R u4 Z1831 4),Z6146,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7069,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z242,(R (R (R Z4337 u27 27) u91 91) u109 109),Z242,Z242⟩,⟨Z1105,Z5373,Z1105,Z1105⟩,⟨Z2009,(R Z6455 u30 30),Z2009,Z2009⟩,⟨(R u57 Z2926 57),(R Z7379 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5540 u126 126),Z1296,Z1296⟩,⟨Z2189,Z6726,Z2189,Z2189⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7601 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4961 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5813 u120 120) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6896,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3540,Z7824,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R (R Z5208 u27 27) u91 91),Z970,Z970⟩,⟨Z1865,Z6262,Z1865,Z1865⟩,⟨(R u117 Z2747 117),(R Z7114 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,(R Z4506 u126 126),Z301,Z301⟩,⟨Z1134,(R (R (R Z5430 u27 27) u91 91) u127 127),Z1134,Z1134⟩,⟨Z2040,Z6526,Z2040,Z2040⟩,⟨(R u121 Z2942 121),Z7428,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4841 u78 78) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1336,(R Z5664 u109 109),Z1336,Z1336⟩,⟨(R (R Z2265 u48 48) u60 60),Z6767,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩,⟨⟨(R u75 Z732 75),(R Z5011 u127 127),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨(R u65 Z1700 65),(R (R Z5864 u120 120) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6943,Z2560,Z2560⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z5266 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z6318,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7148 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z333 u67 67),(R (R Z4714 u120 120) u126 126),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1173,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1173,Z1173⟩,⟨(R u57 Z2100 57),Z6592,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z7455,Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R (R Z4868 u78 78) u109 109),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨(R Z1471 u30 30),(R Z5723 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2318 u46 46),(R Z6789 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,(R Z7727 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z5046 u127 127),Z758,Z758⟩,⟨Z1755,Z5998,Z1755,Z1755⟩,⟨Z2623,Z6976,Z2623,Z2623⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4194 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1059 117),(R Z5306 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,(R Z6386 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2845 117),Z7302,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4759 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1209,(R (R (R (R Z5487 u27 27) u91 91) u109 109) u127 127),Z1209,Z1209⟩,⟨Z2167,Z6666,Z2167,Z2167⟩,⟨(R u124 Z3092 124),Z7504,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z609,(R Z4917 u120 120),Z609,Z609⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5767 u109 109) u127 127),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2421,(R Z6846 u30 30),Z2421,Z2421⟩,⟨Z3475,Z7784,Z3475,Z3475⟩⟩,⟨⟨Z864,(R (R (R Z5094 u27 27) u91 91) u109 109),Z864,Z864⟩,⟨Z1797,Z6068,Z1797,Z1797⟩,⟨Z2670,Z7017,Z2670,Z2670⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5186 u127 127),Z940,Z940⟩,⟨(R u4 Z1837 4),Z6158,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z7073,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z251,(R (R Z4346 u27 27) u91 91),Z251,Z251⟩,⟨Z1114,(R Z5389 u127 127),Z1114,Z1114⟩,⟨Z2016,Z6470,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z7393 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z453,Z453⟩,⟨Z1315,(R Z5550 u127 127),Z1315,Z1315⟩,⟨Z2223,Z6736,Z2223,Z2223⟩,⟨(R Z3233 u64 64),(R Z7639 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,Z4968,Z705,Z705⟩,⟨(R u32 Z1612 32),(R (R Z5826 u109 109) u126 126),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6922 u30 30),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3581,(R Z7837 u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z6278 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7126,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z306,Z4566,Z306,Z306⟩,⟨Z1151,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1151,Z1151⟩,⟨(R Z2055 u48 48),(R Z6546 u30 30),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2946,(R Z7434 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z532 75),(R (R Z4848 u78 78) u127 127),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨Z1340,(R (R Z5685 u109 109) u126 126),Z1340,Z1340⟩,⟨(R u112 Z2269 112),Z6773,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3353,Z7675,Z3353,Z3353⟩⟩,⟨⟨(R u75 Z737 75),(R Z5021 u109 109),(R u75 Z737 75),(R u75 Z737 75)⟩,⟨Z1718,Z5947,Z1718,Z1718⟩,⟨Z2582,Z6952,Z2582,Z2582⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z5275 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,(R Z6334 u46 46),Z1954,Z1954⟩,⟨Z2806,(R Z7159 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R Z4737 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R (R Z5471 u27 27) u91 91) u126 126),Z1178,Z1178⟩,⟨(R u121 Z2119 121),Z6610,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7464 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4878 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,(R (R Z5730 u109 109) u126 126),Z1476,Z1476⟩,⟨(R u112 Z2385 112),(R Z6819 u30 30),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3412,(R Z7739 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z5056 u126 126) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1763,(R Z6014 u46 46),Z1763,Z1763⟩,⟨Z2645,Z6986,Z2645,Z2645⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4290,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1067 117),(R (R Z5316 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,Z6406,Z1981,Z1981⟩,⟨(R Z2880 u64 64),Z7309,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4767 u78 78) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5498 u27 27) u91 91) u127 127),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2175,(R Z6690 u46 46),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7520,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z623,(R Z4936 u127 127),Z623,Z623⟩,⟨(R u32 Z1555 32),(R (R Z5785 u120 120) u127 127),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2436 112),(R Z6859 u46 46),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,Z7797,Z3493,Z3493⟩⟩,⟨⟨Z888,(R (R (R Z5100 u27 27) u91 91) u126 126),Z888,Z888⟩,⟨Z1805,(R Z6086 u46 46),Z1805,Z1805⟩,⟨(R Z2690 u60 60),Z7028,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z5136 u126 126),Z899,Z899⟩,⟨(R Z1816 u67 67),Z6122,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u124 Z2701 124),(R Z7058 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4322 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1088,Z1088⟩,⟨Z1995,Z6430,Z1995,Z1995⟩,⟨(R u57 Z2914 57),(R Z7353 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5505 u27 27) u91 91) u120 120) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2182,Z6716,Z2182,Z2182⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7564,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4952 u27 27) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1563 32),(R (R Z5795 u109 109) u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 Z2484 112),(R Z6870 u46 46),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3505,Z7805,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,Z5196,Z950,Z950⟩,⟨(R u68 Z1854 68),Z6242,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7080,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z270,(R (R (R Z4362 u27 27) u91 91) u126 126),Z270,Z270⟩,⟨Z1122,(R (R Z5421 u27 27) u91 91),Z1122,Z1122⟩,⟨Z2026,Z6486,Z2026,Z2026⟩,⟨(R u121 Z2935 121),Z7406,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z466,(R (R (R (R Z4812 u27 27) u78 78) u91 91) u127 127),Z466,Z466⟩,⟨Z1325,(R (R Z5562 u109 109) u120 120),Z1325,Z1325⟩,⟨(R u75 Z2233 75),Z6742,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3319,(R Z7645 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4998 u120 120),Z714,Z714⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5833 u109 109) u120 120) u126 126),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2507,Z6934,Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5221 u27 27) u91 91) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z6294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z7134 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z321,(R Z4617 u127 127),Z321,Z321⟩,⟨Z1158,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1158,Z1158⟩,⟨(R u112 Z2067 112),(R Z6558 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2956 57),(R Z7444 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u91 91),(R (R Z4855 u78 78) u120 120),(R (R u75 (R Z545 u67 67) 75) u91 91),(R (R u75 (R Z545 u67 67) 75) u91 91)⟩,⟨(R u124 Z1435 124),(R (R Z5707 u126 126) u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6780,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩,⟨⟨(R u75 Z744 75),(R Z5030 u109 109),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨Z1735,Z5974,Z1735,Z1735⟩,⟨Z2602,Z6964,Z2602,Z2602⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4045 u78 78) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1036 53),(R Z5284 u127 127),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨(R u53 Z2817 53),Z7293,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4746 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2140,Z6634,Z2140,Z2140⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7475 u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4892 u78 78) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R (R Z5748 u120 120) u126 126),Z1495,Z1495⟩,⟨Z2414,(R Z6835 u46 46),Z2414,Z2414⟩,⟨Z3420,(R (R Z7755 u30 30) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z5072 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6038,Z1787,Z1787⟩,⟨Z2660,Z7002,Z2660,Z2660⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R Z5157 u109 109),Z911,Z911⟩,⟨(R u4 Z1825 4),Z6134,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7064 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,(R (R Z4330 u27 27) u91 91),Z228,Z228⟩,⟨(R Z1100 u30 30),(R Z5365 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2004,Z6450,Z2004,Z2004⟩,⟨(R u57 Z2920 57),(R Z7366 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4794 u78 78),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u121 Z1280 121),Z5533,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6720,Z2186,Z2186⟩,⟨(R (R Z3180 u30 30) u64 64),Z7576,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4957 u27 27) u91 91),Z657,Z657⟩,⟨(R Z1579 u27 27),(R Z5809 u126 126),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u112 Z2489 112),Z6886,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3534,(R Z7813 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3829,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u91 91),Z5203,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u68 Z1862 68),(R Z6256 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R Z7091 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4367 u27 27) u91 91) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1127,(R (R Z5426 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u121 Z2939 121),Z7423,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4818 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1330,(R Z5576 u127 127),Z1330,Z1330⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨Z3333,(R Z7649 u30 30),Z3333,Z3333⟩⟩,⟨⟨Z721,(R Z5004 u109 109),Z721,Z721⟩,⟨(R u65 Z1689 65),(R Z5856 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6940,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z5257 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R Z6310 u30 30),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z7141 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z328 u67 67),(R Z4677 u120 120),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1163,(R (R (R Z5462 u27 27) u91 91) u126 126),Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z6586 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2980 121),(R (R Z7449 u30 30) u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4863 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1459,(R Z5717 u109 109),Z1459,Z1459⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6784,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3380,(R Z7708 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u75 Z748 75),(R (R Z5035 u109 109) u127 127),(R u75 Z748 75),(R u75 Z748 75)⟩,⟨Z1744,(R Z5990 u30 30),Z1744,Z1744⟩,⟨Z2610,(R Z6972 u30 30),Z2610,Z2610⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),(R Z4119 u127 127),(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u117 Z1053 117),(R Z5302 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,Z6370,Z1971,Z1971⟩,⟨(R u53 Z2821 53),(R Z7297 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),Z6654,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7484 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z605,(R (R (R Z4900 u78 78) u120 120) u127 127),Z605,Z605⟩,⟨Z1499,(R Z5759 u126 126),Z1499,Z1499⟩,⟨Z2418,(R Z6843 u30 30),Z2418,Z2418⟩,⟨Z3470,(R (R Z7763 u30 30) u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5090 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,Z6054,Z1792,Z1792⟩,⟨Z2666,Z7009,Z2666,Z2666⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R (R Z5170 u109 109) u126 126),Z916,Z916⟩,⟨(R u4 Z1833 4),Z6150,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z7070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z248,(R (R (R Z4338 u27 27) u91 91) u109 109),Z248,Z248⟩,⟨Z1108,(R Z5381 u127 127),Z1108,Z1108⟩,⟨Z2010,(R Z6456 u30 30),Z2010,Z2010⟩,⟨(R u57 Z2927 57),(R Z7384 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R Z5541 u127 127),Z1302,Z1302⟩,⟨Z2194,(R Z6727 u46 46),Z2194,Z2194⟩,⟨Z3230,(R Z7633 u30 30),Z3230,Z3230⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4962 u27 27) u91 91) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5816 u126 126) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6897 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3550,(R Z7827 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5211 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6266,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7118 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,(R Z4509 u127 127),Z302,Z302⟩,⟨Z1135,(R (R Z5445 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2042,(R Z6536 u30 30),Z2042,Z2042⟩,⟨(R u121 Z2943 121),Z7429,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u75 Z520 75),(R Z4843 u78 78),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨Z1337,(R Z5678 u126 126),Z1337,Z1337⟩,⟨(R Z2266 u60 60),Z6768,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3341,(R Z7656 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z734,Z5015,Z734,Z734⟩,⟨(R u65 Z1703 65),(R (R Z5865 u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6944,Z2576,Z2576⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z5267 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),Z6322,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),(R Z7154 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R Z4734 u78 78),Z334,Z334⟩,⟨Z1174,(R (R Z5467 u27 27) u91 91),Z1174,Z1174⟩,⟨(R u57 Z2102 57),Z6594,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),Z7456,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R (R Z4872 u78 78) u120 120),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨(R Z1472 u30 30),(R Z5724 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2319 u46 46),Z6790,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,(R Z7733 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z761 32),(R Z5049 u126 126),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1760,Z6002,Z1760,Z1760⟩,⟨Z2634,(R Z6978 u46 46),Z2634,Z2634⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4249 u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),(R (R Z5308 u120 120) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z6390,Z1975,Z1975⟩,⟨(R u117 Z2848 117),(R Z7303 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4760 u78 78) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R (R Z5494 u27 27) u91 91),Z1211,Z1211⟩,⟨Z2169,(R Z6674 u46 46),Z2169,Z2169⟩,⟨(R u124 Z3094 124),Z7507,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z615,(R Z4920 u127 127),Z615,Z615⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5775 u120 120),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R Z2426 u48 48),Z6850,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3488,(R Z7787 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z882,(R (R Z5096 u27 27) u91 91),Z882,Z882⟩,⟨Z1799,Z6070,Z1799,Z1799⟩,⟨Z2672,(R Z7018 u46 46),Z2672,Z2672⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),(R (R Z5188 u120 120) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),Z6162,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z7076,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z254,(R (R Z4349 u27 27) u91 91),Z254,Z254⟩,⟨Z1116,(R (R Z5393 u109 109) u120 120),Z1116,Z1116⟩,⟨Z2021,Z6474,Z2021,Z2021⟩,⟨(R u121 Z2931 121),Z7398,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,(R (R (R Z4807 u27 27) u78 78) u91 91),Z459,Z459⟩,⟨Z1316,(R Z5551 u109 109),Z1316,Z1316⟩,⟨(R u75 Z2224 75),Z6737,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3234 u64 64),Z7640,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z707,(R Z4975 u120 120),Z707,Z707⟩,⟨(R u32 Z1614 32),(R (R Z5827 u109 109) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2498 112),Z6923,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3583,(R Z7844 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5216 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),(R Z6280 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),(R Z7128 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z307,(R Z4573 u120 120),Z307,Z307⟩,⟨Z1152,(R (R (R Z5452 u27 27) u91 91) u126 126),Z1152,Z1152⟩,⟨(R Z2056 u48 48),(R Z6548 u30 30),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2951 57),Z7438,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u91 91),(R Z4850 u78 78),(R (R u75 (R Z540 u67 67) 75) u91 91),(R (R u75 (R Z540 u67 67) 75) u91 91)⟩,⟨Z1394,(R (R Z5686 u109 109) u127 127),Z1394,Z1394⟩,⟨Z2270,Z6774,Z2270,Z2270⟩,⟨Z3355,(R Z7678 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u75 Z738 75),Z5023,(R u75 Z738 75),(R u75 Z738 75)⟩,⟨Z1720,Z5954,Z1720,Z1720⟩,⟨Z2585,Z6954,Z2585,Z2585⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3987 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1018,(R Z5276 u127 127),Z1018,Z1018⟩,⟨Z1955,(R Z6336 u46 46),Z1955,Z1955⟩,⟨(R u53 Z2807 53),Z7160,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4739 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R (R Z5472 u27 27) u91 91) u127 127),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R Z6614 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7468,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,(R (R Z5731 u109 109) u127 127),Z1479,Z1479⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),(R Z6825 u46 46),(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩,⟨Z3413,(R Z7742 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z5058 u27 27) u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1765,(R Z6016 u46 46),Z1765,Z1765⟩,⟨Z2647,(R Z6988 u46 46),Z2647,Z2647⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4298 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z5318 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,(R Z6410 u30 30),Z1982,Z1982⟩,⟨(R Z2881 u64 64),(R Z7333 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5499 u27 27) u91 91) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2176,(R Z6692 u46 46),Z2176,Z2176⟩,⟨(R u124 Z3098 124),(R Z7522 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z637,(R (R Z4937 u27 27) u91 91),Z637,Z637⟩,⟨(R u32 Z1556 32),(R (R Z5788 u126 126) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2445,Z6863,Z2445,Z2445⟩,⟨Z3495,(R Z7799 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z890,(R (R (R Z5101 u27 27) u91 91) u127 127),Z890,Z890⟩,⟨Z1808,Z6094,Z1808,Z1808⟩,⟨(R Z2691 u60 60),(R Z7031 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28418 ok28418)
