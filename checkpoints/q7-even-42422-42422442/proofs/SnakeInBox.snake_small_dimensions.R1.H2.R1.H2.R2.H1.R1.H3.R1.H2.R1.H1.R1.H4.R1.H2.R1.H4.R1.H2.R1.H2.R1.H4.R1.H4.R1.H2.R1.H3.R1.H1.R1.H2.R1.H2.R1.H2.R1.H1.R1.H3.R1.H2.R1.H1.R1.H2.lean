import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s36215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 8560172049193664806954) (lf 90117)) (node (lf 11879686309) (lf 864791193677463606) (lf 11879686309) (lf 11879686309)) (node (lf 7969930299079227113608) (lf 8264979114614571089974) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820872) (lf 8560145008904202862600) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900812294115631236) (lf 13086605347) (lf 15973417070) (lf 900812294115631236)) (node (lf 3422855189) (lf 1144006672784883742) (lf 3422855189) (lf 3422855189)) (node (lf 114912858316945) (lf 9371864829330008408128) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 1044938474622779404) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1261056275651919880) (lf 123151745138723) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 7010609527555859234970) (lf 1144050653250650142) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510288981) (lf 116008409006092) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 90169885884436) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 1080980471888609364) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 7379562415175108132908) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315920) (lf 639585914816921608) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326217) (lf 103365099356196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3359067) (lf 12349472816) (lf 1597587)) (node (lf 61026049810471) (lf 1116994971833925690) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 792714901499052044) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 123158389719136) (lf 8560172060188781084734) (lf 1171471)) (node (lf 135802102669491) (lf 837769590141796382) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609906966728) (lf 7600977402648716738632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1657386792661942320) (lf 7674584203072756809742) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1548437) (lf 918841538850160698) (lf 1548437) (lf 1548437)) (node (lf 499757) (lf 900812289283047464) (lf 499757) (lf 499757)) (node (lf 1117015867454554312) (lf 14161182740) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531563521802424) (lf 1098979474081218580) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 128105521160359) (lf 100065222246430) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 9372062976718496792620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 9002650693891923230728) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 6936768496512700645414) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 114361021104176) (lf 13221666949)) (node (lf 11215908654132681343016) (lf 1144024266179592264) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100948774286038799349235726) (lf 7822320309438543102010) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 1098968476816801804) (lf 1925323) (lf 1925323))) (node (node (lf 97316511015049) (lf 109964249595934) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 1116994970222805022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 8265069198701746569292) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 8781442890692871716878) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 9371810772940340330536) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 14966636582) (lf 1826971) (lf 1826971)) (node (lf 208915397509212) (lf 6494019616045590200356) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 8560118009301034123400) (lf 900812294115098664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503794375) (lf 900825483422728238) (lf 15503794375) (lf 15503794375)) (node (lf 1908965) (lf 8560036922513145774088) (lf 1908965) (lf 1908965)) (node (lf 3195179) (lf 8781505954281794551846) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 936852088934760508) (lf 7305658333200028598407)) (node (lf 1080969475564863632) (lf 1080987065535823968) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080992568731861164) (lf 882802288551657484) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 7748434236364146507923) (lf 1008898686447255592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1144024264971190302) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038938879508502) (lf 9150593983432754987092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 8781532962685419290638) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88858040197222780681601030) (lf 1008916280780783688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287689398) (lf 1008900880973807660) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 1728696) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 96768029491236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1417261) (lf 1008900884195442732) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 1080976068271767598) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 9002803816279254106120) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 828760199379959850) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 127554758180906) (lf 1138821)) (node (lf 26941189349415) (lf 954863186225037366) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 7527136373262611120182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 114358336749576) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885804043) (lf 13087408174) (lf 104466221613116) (lf 2885804043)) (node (lf 7852236837) (lf 864785690750451742) (lf 7852236837) (lf 7852236837)) (node (lf 132506252353743) (lf 9150512907644345892928) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374758) (lf 1098982770468175884) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 153937533632520) (lf 131954482479150) (lf 153937533632520) (lf 153937533632520)) (node (lf 9224218816401005428890) (lf 7084324435803647606824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 116010288283660) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264583256) (lf 93468420816916) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 26940786647049) (lf 1080987068958376032) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 8265006130714777223212) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 846751500762972168) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 8781532974780047196196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 8781496952580097933360) (lf 2483101701)) (node (lf 61026049777679) (lf 927847086018904128) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 9371954895824997842998) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 1098959680723648524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 139648916652158) (lf 127556100358206) (lf 43433863667727)) (node (lf 101717107859607) (lf 954863182198259742) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 9371864833728054919240) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194321) (lf 7010510423617259749390) (lf 16175194321) (lf 16175194321))) (node (node (lf 10551960965571011592206) (lf 1008908582051905594) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 1144006672784932904) (lf 12953559213) (lf 12953559213)) (node (lf 761883) (lf 950356289404665892) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 104463537258516) (lf 2056315) (lf 2056315))) (node (node (lf 128104984289445) (lf 112159850332190) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 954863182198259758) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 9002803832771928522790) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 846777896961278002) (lf 1006706695)) (node (lf 106114751766697) (lf 1080976070419546188) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967755) (lf 9371846811632964010042) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 11140382732) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 116561319460894) (lf 114910844559503) (lf 114910844559503)) (node (lf 136902151184553) (lf 927847081589604382) (lf 136902151184553) (lf 136902151184553)) (node (lf 9003002018649834406084) (lf 9150539935839179931724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 846777894545358862) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 1080971125838446656) (lf 1466531) (lf 1466531)) (node (lf 34638576082975) (lf 9150503887250951602216) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 14161362986) (lf 2056395) (lf 2056395)) (node (lf 1711434936395464764) (lf 7231889378995314442276) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 90067113590792198824411146) (lf 1008898685172187176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503777927) (lf 1008911876090232878) (lf 15503777927) (lf 15503777927)) (node (lf 2007269) (lf 6936741458422261956616) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 114360350015526) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 12617973820) (lf 9740205152082650513412)) (node (lf 3959873587) (lf 1144046256412147824) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 9372062984415078187066) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1098975073886666764) (lf 1957999) (lf 1957999))) (node (node (lf 696341) (lf 864785690750451747) (lf 696341) (lf 696341)) (node (lf 138001528627387) (lf 1144026463994478622) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023641) (lf 9372062998708729348180) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 114358739402766) (lf 8523817079) (lf 8523817079))) (node (node (lf 100616656707719) (lf 1144024269602144328) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 14161510460) (lf 1810637) (lf 1810637)) (node (lf 9408965512754617893054) (lf 97867541135396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33538124898341) (lf 100065222246446) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614601) (lf 1008922871206674478) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 855785093397463048) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 1044936280029069354) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 8781451916583824146480) (lf 1138823)) (node (lf 34637904994343) (lf 1144014370574942262) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 134149546344456) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 102264245608506) (lf 107764756545596) (lf 11476885643)) (node (lf 1499191) (lf 1144008871808172062) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 9150539929242110165056) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983758) (lf 1098992666072973324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3959676955) (lf 900827140072210486) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 7822194198753371848744) (lf 35738222026797) (lf 35738222026797)) (node (lf 729161) (lf 134154579509260) (lf 729161) (lf 729161)) (node (lf 136905775554745) (lf 7674638249566820237332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 97318121824421) (lf 1144037463741677664) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 6051171642093026263048) (lf 942187) (lf 942187)) (node (lf 3244303) (lf 114360215797796) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 8560145030894435418160) (lf 4630618117)) (node (lf 26941189365801) (lf 1116998270368809024) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832771277) (lf 7527136375461634375738) (lf 14832771277) (lf 14832771277)) (node (lf 8855486620552901755048) (lf 792723697592205324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 10939121694) (lf 114362363281476) (lf 113809185431687)) (node (lf 135802505322675) (lf 1144014369366392862) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 9371873840927309676616) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 6936741461720796839950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572064459407374) (lf 1116994973108994106) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244527) (lf 7084387486198430908456) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 1044957720103157796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1007675) (lf 134150351650836) (lf 1007675) (lf 1007675))) (node (node (lf 101716705222793) (lf 131951059927070) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 864793387331960878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1044936279760633894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 7010609522600271380530) (lf 10134560903)) (node (lf 132504104607917) (lf 1008919575893114958) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967695) (lf 9371864826031473524794) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175161517) (lf 846770192460890124) (lf 16175161517) (lf 16175161517))) (node (node (lf 14027202705) (lf 131954482479134) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475176) (lf 1116998268757737502) (lf 136351858475176) (lf 136351858475176)) (node (lf 778329) (lf 9371954907919625748556) (lf 778329) (lf 778329)) (node (lf 991349) (lf 7231970431693979353102) (lf 991349) (lf 991349))) (node (node (lf 125905692598437) (lf 1116999922857476160) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 8265096200508301541416) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 1004407182319927344) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 93469494558756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90068884532267569981440010) (lf 94567664042028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 918844280247222318) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 93467615510536) (lf 16443547813) (lf 16443547813)) (node (lf 3309873) (lf 134151559610406) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92918464454789) (lf 3359103) (lf 12752191550) (lf 92918464454789)) (node (lf 133603213598867) (lf 819747494782369822) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 11945787404) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1080980466318344222) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 9372063014101892137072) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 134149948997646) (lf 16712130803) (lf 16712130803))) (node (node (lf 819747502366670982) (lf 1117004870861127756) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 175926223028284) (lf 9371765739143089799212) (lf 175926223028284) (lf 175926223028284)) (node (lf 778271) (lf 14161576004) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 1044936279626416164) (lf 3252619) (lf 3252619))) (node (node (lf 26941055082509) (lf 112159850332206) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 1080987063388209198) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7010609499510527197192) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 7674692304856976687146) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 855785096081817648) (lf 1204363)) (node (lf 61027123601455) (lf 927843787484020794) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772246155) (lf 9371846809433940754486) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 855761998686830604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1207006482449645572) (lf 109964250185800) (lf 127555966140476) (lf 1207006482449645572)) (node (lf 11437512784544503480342) (lf 109955994992670) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132506252353737) (lf 9371954901322555981888) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 16375513100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 9371720700947792756776) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 14161133582) (lf 16711885013) (lf 16711885013)) (node (lf 136905641107641) (lf 6936777493816350752788) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101716705222823) (lf 1144050657881211000) (lf 101716705222823) (lf 101716705222823)) (node (lf 55530505183301) (lf 9371900847131911159852) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990885) (lf 6936615357632695353352) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 134151425392676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 8560172052492199690288) (lf 10000343173)) (node (lf 62126769446959) (lf 954873081829687368) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806735) (lf 8855301948771138011194) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 882795691481792524) (lf 1925227) (lf 1925227))) (node (node (lf 113259362508938) (lf 102265520603166) (lf 130855843250256) (lf 113259362508938)) (node (lf 9076653869361651925158) (lf 927843783054671902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 9150593976835685220424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506789224625) (lf 7010555459613533536270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15033958544) (lf 918839888039215168) (lf 15033958544) (lf 15033958544)) (node (lf 35738356211743) (lf 7527136365566029725736) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1004399485067329574) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 7674593222366639472676) (lf 17114816699) (lf 17114816699))) (node (node (lf 6789194545579406164104) (lf 92368640786472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 1008908577555300398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 6272640657369000624136) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 8560136018197622521894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 114361155321906) (lf 11208351879)) (node (lf 132504104607889) (lf 1008922874427998292) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125297862) (lf 8265096210403906191418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174915757) (lf 11408850956) (lf 16174915757) (lf 16174915757))) (node (node (lf 10134659219) (lf 774711505823563816) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399027) (lf 954873077803057182) (lf 34638710399027) (lf 34638710399027)) (node (lf 778263) (lf 9371900865823608832078) (lf 778263) (lf 778263)) (node (lf 136905641205973) (lf 7231979438893234110478) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026913085091496068) (lf 918844288233209928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140200686117051) (lf 9372026945722454507560) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 14966734898) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889967) (lf 7231916400593078714404) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 837764100167843978) (lf 900814493138354220) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 1117002666804314158) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 7010555456314998652936) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 7231916403891613597738) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900799099506311300) (lf 3473791) (lf 1044949475108126800) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 918826688060915742) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396644407632502292552) (lf 7600977398250670227520) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735787) (lf 134152767569932) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159251) (lf 105564055535662) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 1117015860944044062) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 1004407179635572744) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 828752501322055700) (lf 17114783987) (lf 17114783987))) (node (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575613) (lf 8264979109117012951084) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 15571083368) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7231970443788607258660) (lf 3178761) (lf 3178761))) (node (node (lf 103915460059301) (lf 131951059927086) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013001) (lf 1144050653250650158) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 8781496930589865377800) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 103365502009386) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 107763548586026) (lf 90119)) (node (lf 12685025453) (lf 900819990696493110) (lf 12685025453) (lf 12685025453)) (node (lf 8560226109437932765320) (lf 9150422830154240180278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 104462731952136) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 10939924510) (lf 16376070260) (lf 1138699)) (node (lf 7852154917) (lf 94561087356958) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573321) (lf 7822347334334842257472) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 1071960072789655564) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 153937533648916) (lf 123156241842222) (lf 153937533648916) (lf 153937533648916)) (node (lf 9224227824150620029098) (lf 774711497971826728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385289) (lf 116009482878988) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953559225) (lf 7527136367765052981292) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 738665108095467528) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 104464611000356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7231970450385677025328) (lf 7158066364012550996100)) (node (lf 61027123585067) (lf 1144016569598197818) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 9371900852629469298742) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 101165002031116) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789794827) (lf 131954482741360) (lf 107764890763326) (lf 43432789794827)) (node (lf 105015777091751) (lf 864791188308672542) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 8265060189303468556360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488242360368) (lf 8781388847497343172622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810581) (lf 927848738104918074) (lf 1810581) (lf 1810581)) (node (lf 106115557187757) (lf 927833887449923624) (lf 106115557187757) (lf 106115557187757)) (node (lf 778333) (lf 14966489108) (lf 778333) (lf 778333)) (node (lf 9187586568371679461560) (lf 12349243412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128104447402121) (lf 102264245534750) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 837769590141796398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7674638259462424887334) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 127555160834096) (lf 13221798021)) (node (lf 91882494649641645491191848) (lf 927853683088670796) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100949364644900102929465358) (lf 8265042167208377647162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925291) (lf 11006148620) (lf 1925291) (lf 1925291))) (node (node (lf 114908697059465) (lf 112163272884254) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288719529) (lf 1144016568389681182) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311307415701) (lf 8855365009061525962828) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 96766553096206) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 1008911880586788928) (lf 1351843) (lf 1351843)) (node (lf 34638576148527) (lf 7527172394363048755240) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 1004399485335765034) (lf 1728715) (lf 1728715)) (node (lf 208915397509180) (lf 6567806592340562624548) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 8560118009301034107016) (lf 918826692624613416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490512007) (lf 918839882200645678) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 104464745218086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1044938479991849020) (lf 1122313)) (node (lf 1080969475564830864) (lf 1117015862554853472) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 131957100478636) (lf 936845484885409804) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 954875276826345502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777875) (lf 9371954912317672259668) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 9002893891570336563214) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952419553314) (lf 1080973874818842696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139650863194298) (lf 1116987273641312300) (lf 139650863194298) (lf 139650863194298)) (node (lf 1843421) (lf 1827000) (lf 1843421) (lf 1843421)) (node (lf 1148555360443547838) (lf 828760198977306660) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 26941055131685) (lf 1080958478233501740) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 954876376337989678) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 96766150443016) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 97867943788586) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 130853293113386) (lf 1204357)) (node (lf 34637904994347) (lf 1008906381753581622) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 7600923349557583544374) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 8781695088973470040072) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403045515) (lf 107214598701110) (lf 7674728343549600366652) (lf 10403045515)) (node (lf 7852236821) (lf 954857684640038942) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595473) (lf 9371873836529263165504) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 12751192076) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269787) (lf 136352529055790) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7379472340983537303592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 122607358050316) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 6567833605142233874452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727649128485) (lf 1117015863829921888) (lf 57727649128485) (lf 57727649128485)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 882780298318807048) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 107763145932836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 9002857881465015205936) (lf 4630585349)) (node (lf 61027123585039) (lf 954868683783176256) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027432139) (lf 9150666024534118629430) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 9932275724) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 139651064135806) (lf 130854635290686) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 1008906378532012062) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 8265069196502723313736) (lf 696403) (lf 696403)) (node (lf 16175194289) (lf 7674593210272011567118) (lf 16175194289) (lf 16175194289))) (node (node (lf 10551960982613777399830) (lf 1008913531397734458) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565801365676) (lf 7084369471799921393704) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007691) (lf 1004399484933111844) (lf 1007691) (lf 1007691)) (node (lf 1040507) (lf 107762072190996) (lf 1040507) (lf 1040507))) (node (node (lf 101716168319113) (lf 113259361976350) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 1008906378532012078) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 6493992579054663139336) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 96768163708966) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1071957878330212402) (lf 2617319431)) (node (lf 97318390276241) (lf 1117004867438575692) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858300559) (lf 7822338323837052616762) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 792726996127137804) (lf 16846250155) (lf 16846250155))) (node (node (lf 11879456905) (lf 123156241842206) (lf 11879456905) (lf 11879456905)) (node (lf 105565532897448) (lf 954868679756480542) (lf 105565532897448) (lf 105565532897448)) (node (lf 8117540287063797563540) (lf 9371900864724097204300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 855785093800116238) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3020234789) (lf 1116998268757737507) (lf 3020234789) (lf 3020234789)) (node (lf 69823216705583) (lf 8265069178910537269288) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 14966669354) (lf 1663131) (lf 1663131)) (node (lf 208914994659388) (lf 7674611236765148987428) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 90068884532267570048622626) (lf 1080956279210246184) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8486430125394151096454) (lf 1080969471201902638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876165) (lf 7231889363602151653384) (lf 1876165) (lf 1876165)) (node (lf 3178801) (lf 8781695105466144456742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92918464454791) (lf 3441021) (lf 882809992917844030) (lf 92918464454791)) (node (lf 92487031319406406267060242) (lf 1144050654458658936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750412361) (lf 7527172407557188288576) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 11811553292) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 864785697394393132) (lf 14295408787) (lf 14295408787)) (node (lf 103916399648939) (lf 1008919572671741982) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 9150666047623862812768) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 8781695092272004923406) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875314855) (lf 927853686511222860) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260913) (lf 7822239236948668891180) (lf 35738356260913) (lf 35738356260913)) (node (lf 794719) (lf 14966816828) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 846777896021753892) (lf 3162371) (lf 3162371))) (node (node (lf 24741897609229) (lf 102264245534766) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 1080980466318344238) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 936849886690279432) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 1098979475557613610) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 9002812845468741419056) (lf 1204359)) (node (lf 26941189316623) (lf 864793392700719162) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9150449851752004452406) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 738668406630367244) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 107214867136570) (lf 8560226102284798001212) (lf 13624500363)) (node (lf 11437260579116744491030) (lf 100059182383134) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132506252353741) (lf 9371900858127027437632) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 13959299084) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 918841538581725238) (lf 1269907) (lf 1269907)) (node (lf 4362575931) (lf 8264916056523206393896) (lf 4362575931) (lf 4362575931)) (node (lf 991321) (lf 1728524) (lf 991321) (lf 991321)) (node (lf 136905775456441) (lf 9002803822876323872788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716168335525) (lf 1117024662070427760) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 6124958618387998687240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 8781695104366632828964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 8781505959779352690736) (lf 2483200005)) (node (lf 35737416622125) (lf 1144019868133081152) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 7600923351756606799930) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 801730896981164044) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 13086605342) (lf 130855037943876) (lf 79174434898054)) (node (lf 105015642742935) (lf 864793387331960862) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 16175145169) (lf 7010528438015769264142) (lf 16175145169) (lf 16175145169))) (node (node (lf 1581201) (lf 1116999922454822970) (lf 1581201) (lf 1581201)) (node (lf 35738356244511) (lf 8264979106917989695528) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1098994318561935396) (lf 1827037) (lf 1827037)) (node (lf 8523833403) (lf 6494001601647080685604) (lf 8523833403) (lf 8523833403))) (node (node (lf 128105521225897) (lf 136349106503710) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 900822184887795758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1098979475289178150) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 132503030833297) (lf 1080977169931173966) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405532717255) (lf 8265069188806141919290) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772262573) (lf 882798990016725004) (lf 15772262573) (lf 15772262573))) (node (node (lf 936845489248256136) (lf 136352529055774) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1116998273120780456) (lf 1144019866924613662) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 729159) (lf 9372062994310682837068) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 7674692289463813898254) (lf 8121131093) (lf 8121131093))) (node (node (lf 774711505958748292) (lf 1144019869408149568) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 8855446054063609479208) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1044957720908464176) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 6567833613938326896676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815948431499) (lf 819749699845537836) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 927851479636181038) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 6567833598545164107784) (lf 15369543845) (lf 15369543845)) (node (lf 3326257) (lf 6567833617236861780010) (lf 3326257) (lf 3326257)))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 936856486981271620) (lf 110510650499205)) (node (lf 837769598262853778) (lf 837761893560287262) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 8855337980866691924032) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 103366441533452) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253975) (lf 107214597963822) (lf 253975) (lf 253975)) (node (lf 138001394393259) (lf 1117009263874179102) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 6272631656766815633428) (lf 17114800375) (lf 17114800375))) (node (node (lf 1035927981128999074) (lf 1144026468625399884) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 7084387488397454164012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 14966882372) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 33538393350157) (lf 113259361976366) (lf 33538393350157) (lf 33538393350157)) (node (lf 119310502109321) (lf 1117015860944044078) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 7231970428395444469768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 8560136020396645777450) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 936849889374634032) (lf 1335435)) (node (lf 61026184060943) (lf 954865385248292922) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 8265060179407863906358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 1071934784021839884) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006484530044938) (lf 112163273441356) (lf 130854501072956) (lf 1207006484530044938)) (node (lf 105015777091763) (lf 123151745138718) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085524113) (lf 9150666030031676768320) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 6272631653468280750094) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 864793393975787578) (lf 12550627467) (lf 12550627467)) (node (lf 4362575917) (lf 819747494782418984) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 14966439950) (lf 15101272265) (lf 15101272265)) (node (lf 136904835801273) (lf 9002812830075578630164) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 97318121824393) (lf 92368640737310) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926090784102505085681668) (lf 8855446056262632734764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 7010402333927667777544) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 6936741474914936373286) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 107763951239216) (lf 11074084997)) (node (lf 35737416605737) (lf 1008916277358231624) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197556239) (lf 9150449853951027707962) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960491) (lf 936838887815544844) (lf 7449960491) (lf 7449960491))) (node (node (lf 113259362508934) (lf 107214866432030) (lf 134154378182736) (lf 113259362508934)) (node (lf 9076653869361651925142) (lf 954865381221548062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 9371954905720602493000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 7231916388498450808846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 7600923341861002149928) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 950362886608748582) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 8560036937906308562980) (lf 16846315707) (lf 16846315707))) (node (node (lf 8560118009301034123428) (lf 819747500822282280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 1080966172666970158) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 6494001586253917896712) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 8781496947082539794470) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 134152364916786) (lf 13355835527)) (node (lf 864788446778294416) (lf 1080980468466057300) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191291231262545068174) (lf 8855392020763685584954) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15369609389) (lf 801737494051029004) (lf 15369609389) (lf 15369609389))) (node (node (lf 12013707411) (lf 878296496611885096) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 1008916274136809502) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 8855446074954330406990) (lf 974919) (lf 974919)) (node (lf 1117027414004498644) (lf 8560145012202737745934) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1026915284114751620) (lf 927851487487967304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200686117047) (lf 837764092583591980) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 122608298688574) (lf 761941) (lf 761941)) (node (lf 140204578889919) (lf 7674638258362913259556) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1053944578930204834) (lf 918828891647868972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 1144024264971190318) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 8560081977201117233194) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7379454313395251101828) (lf 3506559) (lf 13960151120) (lf 7379454313395251101828)) (node (lf 4094058533) (lf 954855485616750622) (lf 4094058533) (lf 4094058533)) (node (lf 114912858317001) (lf 7822338327135587500096) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 1507340) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159239) (lf 107215269134382) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 1144037459110920222) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1044957718224109576) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 6936714443421567451156) (lf 16577880247) (lf 16577880247))) (node (node (lf 1384489) (lf 1144027568137027662) (lf 1384489) (lf 1384489)) (node (lf 106115691389105) (lf 8855274919476792344620) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 15973638254) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211529) (lf 7674692301558441803812) (lf 3211529) (lf 3211529))) (node (node (lf 11611234469) (lf 136349106503726) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035209) (lf 7084387493895012302902) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 103363220307976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 8781505956480817807402) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 8560226092389193351210) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 918834389206007862) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 9371783759039157452854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 7674728314962298044424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 13087408158) (lf 7231979464182001549372) (lf 1006739467)) (node (lf 7852154901) (lf 819749693805658142) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595529) (lf 8265069192104676802624) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 1098981670956531724) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056275651919880) (lf 123151745310766) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9224227824150620029082) (lf 6715389554328785485864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901717) (lf 122606552645644) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 828755799856988180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727649128487) (lf 1144030864524427348) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559217) (lf 7600923344060025405484) (lf 12953559217) (lf 12953559217)) (node (lf 15101272273) (lf 765686706262343688) (lf 15101272273) (lf 15101272273)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7674692308155511570480) (lf 872488965)) (node (lf 61026049810447) (lf 900825488254632000) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249052440094493458500) (lf 8855446061760190873654) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803273) (lf 846758097832804364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 25840603750407) (lf 136350381768824) (lf 8560226103384309628990) (lf 25840603750407)) (node (lf 105015777091735) (lf 900819985864507422) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855378520966094717072) (lf 8855355999663247949896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1657386792259289136) (lf 90169483231246) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1810621) (lf 954865386523361338) (lf 1810621) (lf 1810621)) (node (lf 12953559227) (lf 1008898681950552104) (lf 12953559227) (lf 12953559227)) (node (lf 761931) (lf 1004393987374891044) (lf 761931) (lf 761931)) (node (lf 1121531562716496056) (lf 9002857866071852417044) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101716705222821) (lf 105562780467230) (lf 101716705222821) (lf 101716705222821)) (node (lf 125907840344261) (lf 864791188308672558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 6493920521460625080328) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 8560081975002093977638) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882795696851320965) (lf 3342703) (lf 130853695766576) (lf 882795696851320965)) (node (lf 11216124826914795126824) (lf 954875280852942924) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929432590) (lf 8855337977568157040698) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 101166210138124) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879456911) (lf 113262784528414) (lf 11879456911) (lf 11879456911)) (node (lf 136902151184567) (lf 900825483422728222) (lf 136902151184567) (lf 136902151184567)) (node (lf 134704738771093) (lf 8265096220299510841420) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315699) (lf 7231925395697705566222) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 8855337967672552390696) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 950362886877184042) (lf 2056403) (lf 2056403)) (node (lf 1711434936395464764) (lf 828755800930730020) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1400875) (lf 927833891879370792) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 927847081589604398) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 107763280150566) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899020805) (lf 3375485) (lf 1071960077756121148) (lf 4899020805)) (node (lf 8855301943827363070096) (lf 1144037460319125600) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 44535523156041) (lf 9371954898024021098554) (lf 44535523156041) (lf 44535523156041)) (node (lf 128658162942124) (lf 1044931877552914444) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 5704425491) (lf 837764099630121004) (lf 5704425491) (lf 5704425491)) (node (lf 105016045559987) (lf 1008918473160097822) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827033) (lf 9150666041026793046100) (lf 1827033) (lf 1827033)) (node (lf 136355885383892) (lf 107761669537806) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 88859811084653856798556166) (lf 1117002669690388552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650863194294) (lf 1144008871808188460) (lf 139650863194294) (lf 139650863194294)) (node (lf 14832804045) (lf 1071972722408276028) (lf 14832804045) (lf 14832804045)) (node (lf 1148555359906676926) (lf 6936777502612443775012) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 33538393350187) (lf 1116987275252531244) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 1008919572671741998) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 828760197098258440) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 846777896424407082) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 134151828045866) (lf 1335429)) (node (lf 26941189349391) (lf 1080963975791640630) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 7822284278442500816950) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 127552476479496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 102264245534755) (lf 8560172059089269456956) (lf 11476787339)) (node (lf 7852040213) (lf 1008900880973791262) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556937) (lf 8265096213702441074752) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374734) (lf 1098986069003108364) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080595987) (lf 139651063988270) (lf 2080595987) (lf 2080595987)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 794713) (lf 116010422517772) (lf 794713) (lf 794713)) (node (lf 1693419988264484952) (lf 828759098391920660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727112224777) (lf 1117015865977405536) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 876647) (lf 9126903816) (lf 876647) (lf 876647)) (node (lf 3162383) (lf 8560226089090658467876) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 103365904662576) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 1008911879311720512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 9372062982216054931510) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063176) (lf 747687700647411724) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593105863866925062) (lf 107213658325022) (lf 134153170223166) (lf 9961593105863866925062)) (node (lf 105015642841255) (lf 1080963973643681822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 8855365006862502707272) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 8781397854696597929998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 1080966176089964602) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 950357388916310052) (lf 614427) (lf 614427)) (node (lf 1007731) (lf 114359142055956) (lf 1007731) (lf 1007731))) (node (node (lf 128105521160357) (lf 116557896908830) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 1116992771199516718) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 828752500516749320) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 846777896155971622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 1098979476094484530) (lf 2617368583)) (node (lf 132503030833321) (lf 1144026465202847820) (lf 132503030833321) (lf 132503030833321)) (node (lf 131405666967751) (lf 8265060181606887161914) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 801734195516096524) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940553) (lf 123158389325854) (lf 14026940553) (lf 14026940553)) (node (lf 1116998273120780456) (lf 1008911876090232862) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002018649834406036) (lf 8855446073854818779212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 936849887092932622) (lf 7852679253) (lf 7852679253))) (node (node (lf 88255274378863047984037892) (lf 1116998271643877440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 8855364989270316662824) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 950362887279837232) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 8560054952304818077732) (lf 2089087) (lf 2089087))) (node (node (lf 90068884478223274941366282) (lf 1116985076229275688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1116998268757737518) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 7674611221371986198536) (lf 1876133) (lf 1876133)) (node (lf 3211569) (lf 127554489745446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 1044939579503476798) (lf 110510650499207)) (node (lf 102816619585683) (lf 774711497837576222) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 7600959383852160712768) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 101167015542796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408773) (lf 864785690951942188) (lf 14295408773) (lf 14295408773)) (node (lf 103916399648923) (lf 1080977167783411742) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 9372026976508780085344) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 127552879132686) (lf 8523800691) (lf 8523800691))) (node (node (lf 127004935774343) (lf 1008918479804039244) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702576) (lf 8264961094718503436332) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778319) (lf 1044957721847988286) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 855785095276511268) (lf 3195139) (lf 3195139))) (node (node (lf 33538124898317) (lf 105562780467246) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035269) (lf 1117009263874179118) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1044936277747367944) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 12349423658) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 97868346441776) (lf 1335431)) (node (lf 61026184060967) (lf 900822189719748666) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 9371810780636921724982) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 747675606019325964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 909820593553129611) (lf 105564056191040) (lf 8781587031169715273788) (lf 909820593553129611)) (node (lf 11437512784544503578662) (lf 102258474074142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 8855446067257749012544) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 15570108428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 954870335600754742) (lf 1269899) (lf 1269899)) (node (lf 4094124077) (lf 8855211866882985787432) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 1826828) (lf 15101272277) (lf 15101272277)) (node (lf 136905641238745) (lf 96766955749396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 92919941079177) (lf 1144046259834699888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 8265069181109560524844) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 6493893499862860808200) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 127554355527716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 104465416306736) (lf 4630683653)) (node (lf 35737416622121) (lf 918844284810657864) (lf 35737416622121) (lf 35737416622121)) (node (lf 990906280989769924) (lf 7822284280641524072506) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052579047833768) (lf 101166075904012) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927820697673220230) (lf 100066497314846) (lf 134153572876356) (lf 927820697673220230)) (node (lf 135802505322663) (lf 900822184887795742) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 8855392028460266979400) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 8781415869095107444750) (lf 16175145137) (lf 16175145137))) (node (node (lf 1843345) (lf 1144016570873266234) (lf 1843345) (lf 1843345)) (node (lf 69823350956091) (lf 9371783751342576058408) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 14161313828) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 828753601907441700) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104984289417) (lf 139647641436190) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 918836583665713198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8781388844198808289288) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 12349390886) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 103366038880306) (lf 13355786375)) (node (lf 132504104607913) (lf 1117005966950203470) (lf 132504104607913) (lf 132504104607913)) (node (lf 113813078204559) (lf 8855364999165921312826) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175112397) (lf 1044928579017981964) (lf 16175112397) (lf 16175112397))) (node (node (lf 1204243) (lf 139648916504606) (lf 1204243) (lf 1204243)) (node (lf 136352328261800) (lf 918844280247222302) (lf 136352328261800) (lf 136352328261800)) (node (lf 974937) (lf 8265096221399022469198) (lf 974937) (lf 974937)) (node (lf 958549) (lf 8781496933888400261134) (lf 958549) (lf 958549))) (node (node (lf 1026915284316102818) (lf 1144021520621748288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216607263) (lf 9150593959243499175976) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 14161412144) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 828759099465662500) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 129205167038635) (lf 837764098355052588) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 1008916274136809518) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 828759099868315690) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261177481) (lf 3408255) (lf 1044942878038360132) (lf 110512261177481)) (node (lf 1089973376620322978) (lf 864783491727163422) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192781) (lf 9150485886046581620800) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 114361557975052) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 450583) (lf 102265520603182) (lf 450583) (lf 450583)) (node (lf 105015911276715) (lf 1144030862041055262) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 1004399483054063624) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035920284480454790) (lf 954876383787122766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028272) (lf 7600896322462261133356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 14966980688) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 1098979475154960420) (lf 3350935) (lf 3350935))) (node (node (lf 33538124849165) (lf 116557896908846) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 1144037459110920238) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 7674692286165279014920) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 8781496949281563050026) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1044936280431722544) (lf 1597579)) (node (lf 34637770743847) (lf 1008908580776837178) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 738671705165299724) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270128132100) (lf 113262785069134) (lf 134153036005436) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 136347495284766) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 9372026958916594040896) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792662138960) (lf 828752500919402510) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269909) (lf 878307492936286266) (lf 1269909) (lf 1269909)) (node (lf 532541) (lf 837761893560336424) (lf 532541) (lf 532541)) (node (lf 16711950553) (lf 950349691261059092) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521933528) (lf 97866467393556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128104984289447) (lf 94567664025630) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 9150593961442522431532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 8559928836122088685576) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 93469628776486) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 62126769446957) (lf 1080973871396290632) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197523471) (lf 9371810782835944980538) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958123) (lf 1044925280483049484) (lf 1958123) (lf 1958123))) (node (node (lf 113259295359110) (lf 105564055535646) (lf 130857453863016) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 1008908577555300382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 9372062992111659581512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 7674638246268285353998) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 927848738507571264) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 7822284270745919422504) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827019) (lf 1044957720237375526) (lf 1827019) (lf 1827019)) (node (lf 16846250171) (lf 8781397866791225835556) (lf 16846250171) (lf 16846250171))) (node (node (lf 8560081976655523119240) (lf 837761899331797032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302198343) (lf 1116994970222805038) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 6936723444023752441864) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 103365233573926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 855787295641944124) (lf 11208417415)) (node (lf 1080969475564863656) (lf 1117009265485086804) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297806) (lf 9150539925943575281722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957100675276) (lf 101166881308684) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 12013723795) (lf 900827139132686376) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1080973869248479262) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 9150593980134220103758) (lf 581655) (lf 581655)) (node (lf 136355885498596) (lf 8781505941087655018510) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 864785690750468140) (lf 140200551866551) (lf 140200551866551)) (node (lf 761933) (lf 134152767570015) (lf 761933) (lf 761933)) (node (lf 140204578824383) (lf 8560081973902582349860) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1053936882281627786) (lf 927836090902626348) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 954875276826345518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 9002803834970951778346) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900812293645844612) (lf 3539327) (lf 1071984267011932264) (lf 900812293645844612)) (node (lf 4094058517) (lf 1008898681950502942) (lf 4094058517) (lf 4094058517)) (node (lf 123709085573325) (lf 8265060184905422045248) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 882808885621522444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100065692762246) (lf 109964249595950) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816351084699) (lf 1117024657037197342) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 14161084424) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 7231862348601457147924) (lf 17114783975) (lf 17114783975))) (node (node (lf 26940786663461) (lf 1008922875703066708) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575609) (lf 9150422824656682041388) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 15973736558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 8560136017098110894116) (lf 3227913) (lf 3227913))) (node (node (lf 12684992683) (lf 139647641436206) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906121) (lf 7379535399074901999670) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 7231979435594699227144) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 104465013653546) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1106053) (lf 3375437) (lf 114360618450986) (lf 1106053)) (node (lf 846773498580123812) (lf 927841588460765238) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262142083443769480) (lf 7379562420672666271798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 107761266884616) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 107213927612460) (lf 8560145037491505184828) (lf 2885787659)) (node (lf 4093943829) (lf 837764092583575582) (lf 4093943829) (lf 4093943829)) (node (lf 114912858284177) (lf 8855365002464456196160) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 12616957964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 153937533648904) (lf 123158389325870) (lf 153937533648904) (lf 153937533648904)) (node (lf 9224227824150619963546) (lf 6862963506918730334248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729173) (lf 122606955347980) (lf 729173) (lf 729173)) (node (lf 1693419988264583272) (lf 6936741465019331723284) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 57727112241161) (lf 1144030866671910996) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953526449) (lf 7822284272944942678060) (lf 12953526449) (lf 12953526449)) (node (lf 1013431976714764496) (lf 792708304429219848) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244301) (lf 8560172045895129923620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8560136023695180660784) (lf 1409359877)) (node (lf 34637770711055) (lf 918839886764146752) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458444) (lf 9150593966940080570422) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 882786895388639244) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43432789794823) (lf 136352529252472) (lf 114361960628286) (lf 43432789794823)) (node (lf 135802505339063) (lf 918834384642424862) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609906966672) (lf 9150503904843137646664) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194345) (lf 6936723447322287325198) (lf 16175194345) (lf 16175194345))) (node (node (lf 120958896783508) (lf 954870335869190202) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685107373) (lf 1080956277062221864) (lf 12685107373) (lf 12685107373)) (node (lf 1007709) (lf 1004396186398179364) (lf 1007709) (lf 1007709)) (node (lf 1121530463204868280) (lf 103364025614356) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 97318121808009) (lf 109960827043870) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713432342661) (lf 900819985864507438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8781442903887011250214) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3375473) (lf 134152230699056) (lf 1105927)) (node (lf 11216124835161333661736) (lf 1008918476381487180) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100949364644899552838074382) (lf 9150485882748046737466) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 846767993437601804) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 116559171977246) (lf 14026940559) (lf 14026940559)) (node (lf 136901614297257) (lf 918839882200645662) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704470204565) (lf 8855392030659290234956) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 8781451897892126474254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 8265060171711282511912) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 1004407181917274154) (lf 1728667) (lf 1728667)) (node (lf 208915397312572) (lf 6936741473815424745508) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 32438747504683) (lf 954855489643642920) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 954868679756480558) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 6494019600652427411464) (lf 15638241445) (lf 15638241445)) (node (lf 3326251) (lf 8560226090190170095654) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 1098981675520393276) (lf 4899282953)) (node (lf 1466419) (lf 1117024658647875696) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9372026955618059157562) (lf 53331750412365) (lf 53331750412365)) (node (lf 131956697825452) (lf 1071953475719790604) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 172037) (lf 878304193461829676) (lf 172037) (lf 172037)) (node (lf 105016045559979) (lf 1117004865827602462) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777863) (lf 9372026969911710318676) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 9002947934765865107470) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 1117002671837872200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650796044470) (lf 6863008545114027376684) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810645) (lf 12617146428) (lf 1810645) (lf 1810645)) (node (lf 1148553160883421374) (lf 9002812838871671652388) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 26941055131661) (lf 1144008873016803372) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 1117005965339246638) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 846777894142705672) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 855785095679164458) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 828760199782613040) (lf 1597573)) (node (lf 61026184060971) (lf 1116992772810670134) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893214411) (lf 8265006136212335362102) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 130851011411976) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 102265521307706) (lf 8781532987974186729532) (lf 13624270987)) (node (lf 1387172460931350548) (lf 1116987273641295902) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 132505178579145) (lf 8855392024062220468288) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341966) (lf 13153894412) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2080595979) (lf 864791194952532022) (lf 2080595979) (lf 2080595979)) (node (lf 4362575931) (lf 7600833269868454576168) (lf 4362575931) (lf 4362575931)) (node (lf 8120901705) (lf 122608297689100) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988130267224) (lf 6936768486617095995412) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 57727649128457) (lf 1144037461594194016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1614019) (lf 9371810775139363586092) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 5460875831733246869512) (lf 843843) (lf 843843)) (node (lf 3211535) (lf 8781587017975575740452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7231979457584931782704) (lf 2483134469)) (node (lf 1450033) (lf 1080969473349779520) (lf 1450033) (lf 1450033)) (node (lf 14027432133) (lf 7379562422871689527354) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063144) (lf 765702099425329164) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113809185431691) (lf 107213926793246) (lf 9002947964452679057476) (lf 113809185431691)) (node (lf 105015642841239) (lf 1116992771199516702) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 9150512912042392404040) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 91268994875406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777367054) (lf 1080971125435793466) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 9371765736944066543656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 1004407181514620964) (lf 1007643) (lf 1007643)) (node (lf 1007723) (lf 127553281785876) (lf 1007723) (lf 1007723))) (node (node (lf 128104447385737) (lf 123154966773790) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 1144014369366392878) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 855785095410728998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 12349489202) (lf 9597689991)) (node (lf 106114751766673) (lf 954876380364570702) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858267791) (lf 9150503897146556252218) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175161549) (lf 101166478606348) (lf 16175161549) (lf 16175161549))) (node (node (lf 114910844559497) (lf 131952334995486) (lf 114910844559497) (lf 114910844559497)) (node (lf 136352328261814) (lf 1080969471201902622) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003002017000365523092) (lf 9150593979034708475980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 12349194254) (lf 8121131093) (lf 8121131093))) (node (node (lf 95119098552453) (lf 1116998268757762112) (lf 95119098552453) (lf 95119098552453)) (node (lf 34638307647519) (lf 9371873823335123632168) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 1004406082808283184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 9002776810074652622884) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 90068884532266470469812234) (lf 1144006673993547816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259987013) (lf 1144019866924613678) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 8560054936911655288840) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 130853024677926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110512261111943) (lf 3539325) (lf 1098982775032021054) (lf 110512261111943)) (node (lf 133603213631667) (lf 92362064068638) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 7822320312737077985344) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 1098976173398310924) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558232961156) (lf 878307491996762156) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 1008922871206674462) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 9372063005305799114848) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 130851414065166) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298439) (lf 1080976073842098252) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702576) (lf 9150404810258172526636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1040479) (lf 14966833214) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 936849888569327652) (lf 3227907) (lf 3227907))) (node (node (lf 33538393350181) (lf 109960827043886) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 1144030862041055278) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 12349145096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 7231970447087142141994) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 846777896827060272) (lf 1597575)) (node (lf 34637904994319) (lf 918836588229263418) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 7527172402059630149686) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 792711602964119564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1206988890263601156) (lf 107215269789760) (lf 114361826410556) (lf 1206988890263601156)) (node (lf 11437512784544503578646) (lf 105557411610654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178579089) (lf 9150593972437638709312) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913457) (lf 15972810764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1532059) (lf 1008906383028650038) (lf 1532059) (lf 1532059)) (node (lf 499771) (lf 9150359772062875484200) (lf 499771) (lf 499771)) (node (lf 14564368585) (lf 1004407180038225934) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 828760197903564820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128104447402149) (lf 1144050655733727352) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 8265096202707324796972) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 6567680476157833232392) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 130852890460196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 7674728336952530599984) (lf 4630814725)) (node (lf 62125695688745) (lf 927851484065415240) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 846766893925957644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927820697673220230) (lf 107214597963806) (lf 127557308317776) (lf 927820697673220230)) (node (lf 7010591510958326464662) (lf 918836583665713182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 9150539933640156676168) (lf 64327135043605) (lf 64327135043605)) (node (lf 16174948529) (lf 6936768483318561112078) (lf 16174948529) (lf 16174948529))) (node (node (lf 1843393) (lf 900827140743299136) (lf 1843393) (lf 1843393)) (node (lf 35738356211759) (lf 7379562412976084877352) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810635) (lf 14966620196) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 6936723459416915230756) (lf 17114816747) (lf 17114816747))) (node (node (lf 128105521160329) (lf 774711504548495400) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 954865381221548078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 90169080578056) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 7010609516003201613862) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 104465550524466) (lf 10134610055)) (node (lf 132503030800529) (lf 1144027564714475598) (lf 132503030800529) (lf 132503030800529)) (node (lf 131405532717199) (lf 9150512904345811009594) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175112365) (lf 1098971775351734284) (lf 16175112365) (lf 16175112365))) (node (node (lf 3422724115) (lf 139651063988254) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 927851479636181022) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 8855392031758801862734) (lf 729111) (lf 729111)) (node (lf 136905641320661) (lf 103363622961166) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8412490009117514285188) (lf 918844286085726280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405495) (lf 9371954888128416448552) (lf 106115691405495) (lf 106115691405495)) (node (lf 794717) (lf 14966718512) (lf 794717) (lf 794717)) (node (lf 115457101795695841518534718) (lf 6936768495413189017636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 129204227498123) (lf 864785696119324716) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 1080973869248479278) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 6936768480020026228744) (lf 7449944167) (lf 7449944167)) (node (lf 3391797) (lf 6936768498711723900970) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 13154844740) (lf 756683911430455428)) (node (lf 1089971177395601554) (lf 900812289282998302) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 9371846814931498893376) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 127555697704972) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3691241495) (lf 107214866432046) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610995) (lf 1080987063388209182) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 950362884595482632) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 6567779561946705330196) (lf 16712130743) (lf 16712130743))) (node (node (lf 8486322021408760414342) (lf 1008919577168183374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223011888) (lf 7822257251347178405932) (lf 175926223011888) (lf 175926223011888)) (node (lf 2089183) (lf 15570985064) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 12349374500) (lf 3547567) (lf 3547567))) (node (node (lf 11879686315) (lf 123154966773806) (lf 11879686315) (lf 11879686315)) (node (lf 128107668971721) (lf 1144046255204073518) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454227529) (lf 8560136001704948105224) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195205) (lf 9002857878166480322602) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1098979475960266800) (lf 1335443)) (node (lf 25841409253391) (lf 1080966174814896186) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 8855392018564662329398) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 765693303332175884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1207006484530044932) (lf 123156242235488) (lf 7674728344649111994430) (lf 1207006484530044932)) (node (lf 101717107957911) (lf 139646432821278) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353681) (lf 9372062987713613070400) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138928) (lf 7231862345302922264590) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1548443) (lf 900827140340645946) (lf 1548443) (lf 1548443)) (node (lf 4362575917) (lf 864783491727212584) (lf 4362575917) (lf 4362575917)) (node (lf 16711885001) (lf 1004407180440879124) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933496) (lf 846777894948012052) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101716168335497) (lf 9664053278) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8781289765007005958152) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 828759099599880230) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 9002947953457562779696) (lf 11074183301)) (node (lf 62126769446953) (lf 1117002668415320136) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465414) (lf 7600959380553625829434) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056427) (lf 1071946878649925644) (lf 2056427) (lf 2056427))) (node (node (lf 9731956873) (lf 107215269134366) (lf 134155988795496) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 1080966172666970142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 7822347340931912024140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846332147) (lf 8560081961807954444302) (lf 16846332147) (lf 16846332147))) (node (node (lf 352291) (lf 954868685058244672) (lf 352291) (lf 352291)) (node (lf 69823350956079) (lf 8265006128515753967656) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 14161330214) (lf 2056415) (lf 2056415)) (node (lf 1144052310303654074) (lf 91270471270436) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 8560118005452542083208) (lf 864783497096069160) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893181639) (lf 1144016568389681198) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 7010510420318724866056) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7231979452087373643814) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 882808893406216252) (lf 13356032135)) (node (lf 1080961228892078224) (lf 1144030863249358932) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092566125265038) (lf 9371900854828492554298) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957100675244) (lf 846773490995822604) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 12013756563) (lf 918841537642201128) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 1117002666804314142) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 9371954909019137376334) (lf 974871) (lf 974871)) (node (lf 136355885498580) (lf 104463134605326) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 30239724216359) (lf 1008916278633300040) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565935583414) (lf 954857684640055340) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305045) (lf 1507411) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388927) (lf 9002803831672416895012) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1053944578863022218) (lf 954857688666898476) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 1008918473160097838) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 96768432144426) (lf 3506487) (lf 3506487)))) (node (node (node (lf 900812294115631238) (lf 107213658325027) (lf 15570763880) (lf 900812294115631238)) (node (lf 7852236851) (lf 1116985074618007582) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595533) (lf 9150503900445091135552) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 936852081955274764) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 153933104447496) (lf 112163272884270) (lf 153933104447496) (lf 153933104447496)) (node (lf 138001260109995) (lf 1144046255204073502) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 14966390792) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 9002749779680795328532) (lf 17114783927) (lf 17114783927))) (node (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575601) (lf 9371783753541599313964) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 16376389748) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 9002857874867945439268) (lf 3293449) (lf 3293449))) (node (node (lf 103915728511141) (lf 837769595913191478) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 7822257256844736544822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 7674701293364533772296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 7674728333653995716650) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p36215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487633c867d0b61478618e91e0a43719b43a952138ade484a90cc873104d47562b791d4a42f1e840955215862e1d12909c57f104e21cc8eac7a110e247528ecc507095647623f0c7f50fc148461b8920f905e483641887f0a4170c748dd52098a3e18943925207904e48164398870a3eb47948fa52018ade1bbc1a98750a3eb480458986c916120c748fa8a6ca4070dc419f8b02a403480409b8b08a4031b2418e872b0ade29b40799202a3fb1b2446c88db061a47ac58891fd1626047c09b8b09065629b42b880f324022c64395920386820dc43f487eb10e621a43d08867025614a43a252018abe15cc36b85190de61ce43b0876323960d742ee82cb0e4947fe31286baa3fb14342ab856b061a1b242bf8829105e21a441888670fe21d14394872b0e622c6458385770de60c945848371065a1d8a8fdc50d0afd47e63a891f790e221cc3f48370a3eb0d042b885572376476c43384d510d220a42bf51f382221cc42b880f704d20d1417087e510d21e8c09551f18dde0cec8ed51eba3d629b28f7d0ed0e8947b64348866a3d71b2407991e98a0e12ac2ad80e923b1477628384ab0aa647728f3c5710666044409551e5826626da8eec0e923b9478e40d883110da1d128f0c74521da432a40bc859102d477e255850123bb12f487790caa3b715bc39591bb0ea2219c4348874a3b312f408191d7902a21a43cb51d58256137c3a851d38e721bcc2bb83590ec547462ee8760a39f1d142bf90eda1da219a8e6c6f30aee18342d887370cf21d828e5c4ad0db219142d851c98a5e1d128e3c8310f51471638491c3905e20c442e51c186e246fe3d091bd90e61fa28ddc72b0e8946e628c8720829b00dc0a651b78a2e159c26551b58aca0e8c26551b38a26041a872c41721c91ede03487b710c21de28d8c5ed0bd613f28c7c6490d1145a639c86ff0ec543d60a285ed22d10b360a282cd055613f42f6918e859b05140b982cd0dea43d28d7c85d235b20c43ce516b8b9e45aa8d5c5c10c5d46a62e08660a34f07f419551a58b9219928d1c5e90d110246048854ea343147c27e519f8c86076a8cec5a70cbd466e35a85c10bc60674317514d829245328ccc63b044a02240e651978bc606748a9519580ae13f2882c4e709d244128c9c5dd0d114646044821f0399463e02f8174a31b02340ee518b8f8a1e264128789012d46263df87aca30f05243608276a30b052436282768ff720943fd518390761eb28c0c3c1080d45fe10185c90dba1b8c38c85670996153c8af86410cc945f62ef85b0a2f70dec1315179810e02728bbc149002609da8bac085012d45ce349865ca2e3145c27e516fa1fa18c28b6c6a70c6145ae26386e4a2d3017c0bb50f58bda13f2393c04121e91c7e38f84e90e4d20fe428883ea2cf18f432f411982360464011478590c61e128b2c87310a5458e2d386888ed71dac002476d8eda00128b0c5cd0cbd43160a190c4a2bf10cc216854e8f3f041c3bbc7770f3d05660a185c702b145762e6915b828605628acc05b09f90ee61c783b8a2af017c27e51558bba18ba8a9c05902e945463c288630f99453e2e881558286055288ec1432239453606d9120907721843db47bb8286010c2e981588ee31dc43dd47758b261dd441d514b8cba452631f86410a9d090e12191478f6e21843e551458b62008c0b785b100461c048a1c0fb057d45062b3812682b7050c2e886c102b6002c13b513f8d821b720e4c08703ce072289ec7b90f83218c3e0513b8c86077289cc117060944de0a1815aa26b1efc3c15133871e010c2e983b4a2630e3c02185d3076d44be0a185c702a91efe43087bea25b190c330512ba1e2049a894c8250f11449e28b91258ace1332891c7870ff321443fc51218d8209e20a9c14302a5447e0a180430ba6055a3d8c8510f6144762e886c104f2002c0ad48378ee220dc2c946678c920772331c6630b2e199a88bc13f009a087c0b240bb90e61e8205cc0b9002202ea370c6c10dc1294e88e911708e61194529511da22e28f42348a36a2370524089811704f1446636a8a5ca22f290c524846d1469445602585d902c9444e2e0862ca223024c2a7510f8b6219fc330510d89ca138c045808f0a9d442e046864303bd44261ba910790ae21643f651058ae616143b0854908b12d7e0748b5e8c6f212c40046358c6e165431a51038ae612b428a84fca20306140be8db2a1ff15cc23e840f08b5439e2ba90e6a1fb0fc41f284fca1f7192434550f98c96077287bc3091c8b1cf439d85b0881339741098e44880710242738402a1eb0e3c26385cf077143ce0a185d302b5191632386450a9d43c60898115004543be414860b90d22052304c60b0b121822876c869105143ae0a18145037d1d6e2bb84fd0eb6153a26cc4df09b21d42874c575077e103c23d845aa1cf0efc22f50e5877e15cc241845aa1c71ce43b250e18ae612342b08586a1bf1ce436282788d1f19240ef468d8d1e167c34650dd8f4221cc3ca50db8dfe0d8a86cc75121af1ea4418887aa1ab07640ee81170c960c0e326854e86030c0c2a68300a1a7170c31650d1861e0dc2867c269052d433628987088a470ce486444d18956134429184bca19715ac28085530afd432607b812aa18f14342bd50c5807e056a861c0db04ed430609d814c9b17430401780291b15430671c80251b61) (ReplayFast.packedGroup 6 0x47e615c8744a35f03cc8fc485b895a144c2ff91af0e1a137442d885d109620c4400879d07c203fc1ca80e3099546be28980670bfe041c8d7870ca573219c3a252b78ae203cc09552b5a20e0dba959c0e324694ac63f483728fff21643ff52afa3aa03fa956c06713b14a869508106a55708d45ad52738ade1ccc93947d590a21f52954c7330ade0d1c3778750a427484c26b84d521b14a9e375870c897712ac25d52a5a51e0dda951c6d323b149c62b89270a543137c386529f8de61c8294ec47508ee11bc5c18b8121d22e123b9c005104a1dca921c5712485199e0a38666a53717042d8529981e6040a5b2c33d16c943262b8835321914a5e0548b5ca52b15c41a790c8a42f0efc90b481b9062206a6e1ce0b1b6a06046e1480d90e6203289dc5dd0d0d04260a3913a81ff042426b80fea5270d4493e52918e3a4834911528f82062c443f6528d89ae135414c5233895a48ca945c4ad23694a263f983769093212c42452878dea183438e5285867e2a0a93ec15f053149d624290e6a3f31cc43749168961f15c458748678e120ae615c8866a3cf0ccc0798371237e479a8f2d0d124f646f68f687eaa2d30d3486cc56f21b12c5e36889b78a2649f2438c9b710e12c4e9368708961315bc8fc4871a3ca21c2583c57724e929b6207854e90e321c458b8b13161229b45838b1986261cc4582c6d1239d29b65828b190aee29b48b44b1996322c4c8de8b08a5071ba42859252a50349843844a6d96262c24582832d25022c641ae8a6d160e21c458b850b0ad603cc58590d0a5032c4c4388b170a160cb437492538ad6155c3959252a4ff144c07986d124fb040c8d78708857321a442a42b7856e13ec15c527b8e621b4490a50d9a1b204aa93cc5390a760c1293bc4ab0d9e12f293ac35d22d149ce374833523f149c609591bf06e949be22880b896072c0c1b9526d8c1621528e7c56b0a16155c8e75127895a449a935c29705c21f6c3f2c8690fc945968b282968fb321cc3ec526990aa1c228b2d1650fb1207e902885289c321cc40f84e0a4cf1be437e85b0960b26dc5828871162e1bac58992658ad6142c2ab857f105e20c442e92638da24332930c28b0205497e9078374a24b12b4892525d8a5e48023fac5730932146c2c347f38fea1fca92dc6d30e11496643c880f9096203a8e0c57106a6470292bc6d10e11495637590cea4a71d44903857ea4a3143c927c5f90e1949360748100a43715bc1aa921a8af7142423b857aa49712c42a752498bc618c2923c4b3095a03ba438d1e510e149163959200a3fb15842498586a3831cac8e090c88f431fa43f8887310621e8441791fd0255490e8fd80f3106604ac3d5c7f50f55490642c80e30f32040a91fc2891ed11f7642c87dca3d7040c8eac82b162321643cc48d98dea1bc42d848719612236458c8a6d068215bc8f580f30e560c741b887e90fd61fb43f8887310d22164418887123aa219c3cc882f0ea214a43a284d524621b540818b131622038c28e92218ac648d2901c87323a9470686b9200a37b155c18e9231105e20c43f89202962b481c9184b0fa38204aa586c86910ce1d1a585c7e90fe221cc41887a1105e04ac294857e960746f443848db863a0dc246cd1eb0de6236c58491d3160e2c0c58688d90e42139c28c851d0a3e2c445898b0b0aa615ac58790c7104e21cc3d08a6d01e64882587c57708c611dc2358b15161e103c90bc68108b12c0e46d8b0923a62c1c37991eb026e2c4c2aa8b0311b21c8438f84ff247e29b4828c56b022215f4413887301e60d2490b48d991b62c248e986f3058a2c14583857711b20e0c1be876314da1cd4828523f88ea11c458a86251615486690c87a0a47b1144345523b8e6e1cd42d8520d89621cd436347a98f5248341b95239844a40a2266c4ad0aca133291bc6d523b948d625684cca4670e8c26452318ad647ea917c5690902103c21a522d8b82197a914c0e3020547d625684c891b71bcc2bb91f50ec6236c4db8b130ad62c541968557160608e41ba87f10a1a20c4417857ea39b20c441749b7826a26da46dc6f323d648a438e857723ea1d842ee86690ec61c844db88d911b6189430c86810d5a1abc58591cd16062c3c25886c7053605cc9168135162548b61de850908d615b42ab857f1f924104413821310e6203422251f58de647ac914871d11b2236c39a92230e722c1c1898369065647d2914c6f30a322c4428e9229162548ae86e8102a45315ac8658827105e21cc41887a10fe248ac536832d0aee03cc09791e7160e1ce4914876116062c540548681161d48ae2bb87630e722c1c536808181e6479a03fc07f000e0202912c7390655488e30c91cca2db17742e0916ca3fb135c2bf51f5962a48ac58451eba3ca2c248fa8b190aee47f446c88db24462c4c28e91eb16221b5c36c855f0b0e0c749128b1524572c0c12e8239205948963798577243a124c3b087370cc9488e2ab850d0ad615fc4138829105e21cc43488310f42219c3f892250d9247d458c91e51612488c2bb86f3162a1d8c914c32d1606489e11c8374a44b15ac8f28b0923ea2c6437985770d92488c3b18761065a1a045818b0f243e2c1c1ae8b0514da03dc054812ea4471ca439c874506262c1a910c1110ae204ac1a48b02a0a30a441a29050a43f1cc41898744a0a309d418b826920a1)) (q (ReplayFast.packedGroup 6 0x18c474862704ae0eec5c385670a3247ec5c1855525a6209c414882b10122c448da9217170214642b383e104ae189c07988eb11de47845c28d5f246a173c36b88730d7546d628c91b4a3f714642b383e111d623bc8fd91f5099610d436b86d901da03ac2088413226e16c4011816d037947ee069850d01e60f841d783ad226e070c1638b6923f6209c2c051fb814202ec8fd812e877714341dd48e980c604d45c48a8911d2414433152179abe132a88ac6f70e45414609a8b890a1a1604413905117022a24079911523c248bc5c25115826a2e248288b81151203cc47588ef104e47845c28575075a0ebc256865f222a18fc069915f016243c28f0c80d01760ef43b650518a320f84315840307462e0c2aa92d31052202482848e98a1a2e1c1ddc55325a6209c41480bb101a182c1dd8b8111d22e0c1cb88ed81d212ea474c3bb170203cc07484bb072a0f449178b850edb4a5c2b643bb80c603cc1f0817b11da23a41e6851f0c564b3c2038403170a0eec1ca856d0976028c053802701ca01a43b6877aa3bf0efc1ff51cb97020e5401e85cb07be0ed41dd83bd085a116c5c251af80fa467e01c803d0995015602a84fca3230eb48fa51158aca103c062843508ba0eb48b3510f8b92172c38e84f707fd44062af8586a1ab03e4011505188064b3c1ca83a325992c2e36b91ca8adb15b496848738c7a443a434c55723c115ae2b58b0a8f4315ac3d04863828e4352430c111235d2166377929290af143482848518aa6477a422c28b257d210e2429216829b16fc0a64839828e467a41ac13d232120c60c191008ea3061c88a41c9827e0722096c5710259058609e81608b0315ac2c0426b828209aa0b2c13d02c9058e09e8162839b04fc0e641cf827e073a0e5c13f0395074609f81d0873b0e341ce439f871a0e7a1cdc38d07350e861c683a0897f12ac25f44418ada110225ec4ab097912e625584b88adf15bc3a841318ae204c2094c571025104be2b8812e8ea715bc3a9474f8ade1d3a3abc56f0ead111e2b68446888b15b4222443f8ada10fa221c56d0885200e4188802800b2144002477d90a21df2410c86310411db6431876c8fef218c3fb47af90c61eba412c85910ad1dbe434876e901321a440447d790d21f5a298c8730a611f8e43987e28f9321cc3e447e78fce2112411c7e7108520463f388108ffb1f9c3fe4793904a1e4a3bfc8250efd1dae430876a8f1b21843c645939072164a410c8350b2514c641085308edf208c29840058ede00128b4c6e90e6604448b44167827a059a2bdc56b0af54b5e07b812b8ae204aa969c50d0afb15ac2be52c58d82037414f8276a467145c2b292328eab15bc3aa52a38dd64332291c5710a4517fe2bb85fea36f12b48db5199827e46628c6c1472319454e0a29152a217051c88546e18ba21b82890c149224148362f490faa1f3051c87c50e38aee438a86fc14921bd1a3e0a3868e87630e3c1d843b7871e0eda363c4b10d8d038625980e082af050c0ab4177828a05da0bcc14502f107660a381d88b0f15cc2c34175828a05d20b9c14502e505c60a28170899f12b426744cb895a132a20dc39308350ece1c783b2876b0e3c1da445b8aea116a1e5c3910795077e0a381de83b7051c0ed41dd828e077222ec57508b911662ba845888bf15d422f44618aea11823b4c5770ed11d862bb87608ecb15dc3b24279829209e213bc14904ed09ce0a4827284eb052413a50c38292430a3b1c5770ec51d9e2bb8766a3fb1be49065197828a465a870c51b21c10f861f0813513ad20be08b81268f3347f4081457f81d2040a1f0cb8907c2155c286856b10e215fc41588590f324a8c5c392c51702019c41752c5971214342ab856b0afe20ac42c8799105221a440492c525a6275c8dac4ad0a1a357c8da91b717060e5496b8063105f20bc08352d78c4a4b3c5c292d5881a119c21252d3971212b428685570ad615fc41588590f32357c8da86629abf038c6af52d1825214b422052cf877e121c20352cd97062e142068424a59700e403e92c9802603ba963c0f5218f14342b5810723aa431a962c51925462e1a95ec79f10654a8e28690cb01d220ac42c87991abf040c417c0f315110f8616a83e0902b207c38443e190e22e345c483e1102a2e042ab879a902b2e345c48517170e205495e43e19712357c1f048158956155c28690cb105220bc41588691062216440a885d0f324a8a6afc871171a357c5c585fb20fe1b4484185c30c5e4b0e2cf865ea57b2e344388b8b0bf641fc5c386cf2106170c36d85a10c5d4ae62ab872b0dd24ae26afc8711abe35842ab850d0ad615fc414882f105621a44188859102a21743cc92a3170e159c36887090e1e137c081810701c60634265911f1eed4a8e36784b90e121c3c1ca84df0be2041c03192bd0805474607a82988bff1bf48e844c981d24a8a1f0c871171a2e245c085ff09922e1c2b383e0a58317fc1f044c997022e3443884c921954afe1468f6aa5431f943d151fd81ea2da28fdc34f16b9202e43688311015216e40d886c909715cc8fe48018b8e18c23cec15f1f791e6e2b591fb099320bc415883110b221743cc92a087c312b4033851310b6137c26d81070f361e744258831100221741f0870f072a1b2426452bd893a275a950c51300ce17fc95052bb8ad615fa95cc50b2571) (q (ReplayFast.packedGroup 6 0x15f29c4c68108b1277e1dd813713bd435e86b8754a70f4d7c1dd53858daa48529c1c5dd24754e06162937f8ec61d9c94f87250e6e1cd42ee85c30b614bfe1a592fea6fb48ec3b0537b8c9a024c0ee537982220d2409653778fbe1f748e390c990ee4322909c111069a1ccc90953758dd21c22311c6170c4616c29b9c5c90c7a16c29b0d1c32545277e1dd936113bd48563989214a63b435c98e536f80124dba9b8c73906094dbe2b4912aa6db448c1ce536b8bf61c3a9b4c62b0e494d9e2b4854ea6c30eec9b0935f219620a4305930ca63b044498e5365826626729b1c18920414d86283850d172d4d7e09989e0a6bb1ff43da49df8266277a9adc6270e3d4d6634286830b614d5e2e583b4a6ab0f2c27e45318e6214c29a9c5c321a64d462d086dca69f173c1d8534da39a4aea9a5c6bf0db94d264128708a68f1ce43b45345877e116298ad31508494d0e43691cd25a54d0637886c6a67f0ef4926533d8aa61404238839725d94cee0588022a673172c1db533780b205e299ac6f30e494cce3798760a66309bc363532f8dde4ba2996c6210b614cae2e983b8a653203c416532789ba1102992c46724994c8e1a2811125ad49561a29254a64318f4330531f8bba1a2a589cb1309794c761a692b6a6371b14861531990b61d0294bc0e9252e4c3298bc427262b14ac3a0530d8ab603a49865313872a038c2654b8d971a0f7a988c16b0e0217ba987c6f70e494c3636a84bca61718ac31083b4a613013c03c52f78e561ba497b53078e721d8a977c1170e724bba982c7630ec20cb4334812f08864c0e40787a6a60303a48ec52db8a1a03a496d52ff8cda1d4a97ec72b0e9d4bee08192f989be1c2297bc66b0e9d4bd627b8724a5e7475c07f52cf8a5e15ba92ec0bb240a432692e90c8a203145488049d7882a19ec22c43bb8776275a959c72b0dd21d3a94ec2ff0a9d46d6900881f254543be39c854ea1ab168436d4b8f811a199a475c35311d648025c6c4dd020d2e2e933876097131ba42b74b878d924aca5c2c64508ae106a5c1c41308692e061de84409043180c410883c96bb0e5407191b69513172432f48ef8822153a476c0fb21a923ae43d876da38e04ba1ddc13507750f8628e858687770eec5c4876d170611c45c0846307c201d45ae862908ce2e142868403072a4b3c28b8b871706155495d88290c1623b23b6c3bb171243bc5c0846b170a2d743b68b8d08c6103c28688eb11de15a49178a89072a03cc2ab8b8b25762e1c4138829075e02ec8f691b508ba1a043688b8f242f1cac3a051b5814202c40578129004614bc0758747061a44aa877c3e116ba1db45c68b890776118c03a862908060e541d18b870a1a2e2e2a986cf21962da687784b896bb2e241dd8463171611dc23a846f17022e0c5c283bf081e116491783a522cd1e6603a92f28edb2e242ab850d0776118c1f0876d170a46d494e8b8b0c4e485c5c084711706103c3cc8063017e11743348681171e1cac95d882710564814588874f09be04023cccb890aae1db45c283bb07c24a745c58627242e2e042388b83236a14341f08627242e095c1dd8463245e2a2406980f3014219545ae92f5170e0ebc89b81c3058e1e645b48795069e02ec09752f5872a0f8425a84bb076e207402187770f32070a94ed29d08ee02fc5c092f38a3e18ac96751b587760f848da8b8b0c4e485c5c0847117060f84313825701c60eec23188eb11de195432780e9170e146426686d70b6219fc35d521780ea147c96751b5877611dc23a8b81242e2e0a3b6c50d0776118c1f0846b08ce2e045c180750eda46d41ca8b87242e4bc625d860b10524aea90bc3e100ea0eec23191b5242d1dd63ba8240a5df1d84224854ea5db12ec30588290af94bae37492e98e5615ba973c50d0b014b962e783b4a5c7103c22c46e58cde111236fc6e50b321b7a970c5070d9e156c934c4bd23b2182c26f9268a5bf103422052dd8b72430296dc5530d9e4b662be90ef09794b462f481788ee7191434545938ee6164a966c6ff0ec54a5e8eb8100a28705a48a14705a52e1c12930c82524c24a4c1ca8b738d92133a1ddc13517120eec5c685130aae4aec414882b23da209493d86d116e64a8c3848b690dd22c1c5c747d38d9e4a8a3bac7750fa543ce02190f2a57f470c2c0529789b60f72949c5f90e1d49863ff88250bf20f7426d870ca49b103421f521781d22e1a8fdc5190e3e47d491a862123c11e661f082c70f31478602083b4a39719b41a88754a36b0e8c3b64d5f8856153a3b6c62b08050eee09a8a891712357c09a8b890a1a2a2407985670a320eec5c1855525a620ac588876d242d4146395921a8edb2e0c1ca855525a620ac588882923da202428684250a561d04930874687770eec09a8b890a1a2a24079849109022e045c283bd0b02209c05d880d0ed9357e5c3855325a620ac588850d0aff03cc2bf43bb826a2e242868a8901e60f841dd8d5f0ace14648288b830aaa4b4c4158b110202038c91a84cb1c121b6401e80750769414609a8b890a3246d42b3850d07c223ac4779051017e01ac03880752396132c21a80eb0826008a8dac50d0ffe20ac2c05051826a2e2454483e120a2189c12b91fa9abf04d45c4850d151203cc5c3855325a620ac588924c91d300143c348738f6644a404f43bb826a2e242868a8907c2) (ReplayFast.packedGroup 6 0x4662a51c08d0d1d4e2e280938aa433486409754a18bd2454aa4fc575052b023402c80bc85270a5426f82929bab062c0c68dd4a93b147c03e549b80620e748918098a93300a4860549780be016422d54958b9a07ec33254938c8607dc8c653d38bae4f4aa48c087277d4f4e2dc93d3291d48f631e85e90d5248f2a47c02f2181523689983b5007a070a9dfc63b041e09149df81cca91701342ec9489842609148a3d14702c9521e043820903993c5ea438f17050e3d8aa43c27d04f63be2a42c6750ea5520e1de846b0881520627d87610ec617a4159817899875204652846b1985328623a846f08ee3282a40c46708e232b2a3fc63d0cb951f606184a8a8bb0144a2e547b8cfe0f1422c54798b82172438e54778a12160297fc73325fd51d626984dd0afa486409554738ad2049aa38c46f0cd651bc3a784d509b615f4994843ea8df21e443d880f239a10fc269857ca8db00f42e283f5076951ae32185cd03f61982a34c0bd01a5519e0fd8154903f1ba440f546583be081aa31c3cd0c593cce27b84e9080a0ffc06684a69b7736ec0c58185031e36a26ddcf33031a06046dd5461a8c2518c8164f339e6636aaa31cf6103ea39aaa30d4611f0207c4743546183de07cc721545fa8be3df474081f1204d517ea2f8e6503de38f2a2fc1f503e63d72a2ec03900f9516ea2d8f511cb207d47fc545ba8b607b40f48e42a8b7513c7c054598a1611d49e85457830206147ab51ab8d4e46aa045c08b016551564c685f912c1389e0198037005e389aa29c2dd1ff94b6628092d8a8a311f42c3544f9d0e07ac7fc544d9ef639fc0f89024a897071c7fc5449a3b20b42736c1e71cd9511e1418f30a88b19240ed4f33830e3ccaa21c1a702a551062e690c4a87f413478b828d1ec538cea1f8e3303c6396aa1fc1eb03ce3d4a7a1ce4d1fa607c47a141558b9a055299bc5e9266d50f69f690c0a877110ca1cc5250af950de3b287670dfa48eaa1ac5550af950ce2aa84750af950c60a28143037950be01f84cea85b00fc02184caa857168c2d4868aa853165c34554278ace47d29cbc68109161aea95fd39725752e1e4128b11170d493e2858477257e493a9f1d3e3105150962898102970f144c9518b870205508e36094218b921b72a0fc2750d8a1b0c3b1541d8dba173c265541b8a7214ec183481f8e12207c3a75419a36205e2a0bc41700454a2e28b928aa6370c1c98d8300a82b499c3b3541380e201ac01154118e621d12a07c48527ab1a0435d53d38c0a49a641187b4a3b347649ea851327a61b4c2a980e924d138de03a8e36a7a70df416486df23b2144c9ea82c307064f4aa06d21925a5502e95d882b104a2c4494053d38da2155c95d909d10560c5c41287090dce1bac9e987630e722ffa8ecc2c923b204cc52e52538dde494a8f9c31723e5502695082e0a3b30b2416191d8a80f09fc14b53d5826e0b2416193d5280b33848ecc0e923b1500e9ae839ca8031c2415c874aa7ab04dc16193d515de1b4c8f480f515554f5609b82c301e64f54a008c1d0fbe31629eac13705860b24a0186df27aa0d643688c1d215a0d3c5f4540381e6500636991e8a7ff181403493fd8efe21029fdc451094d4fe62339255881a110a3efd2550fbe4c8a9e4c0f52791336666c866f17dd4fde3988746a4ab03dc92a53c781d24f1a9fac1130836153a9cdc11304e51f7e8e387de82634e6c09853f38da21cc49f8c317239d478e8f184bca7df1cdc3b44fdd9cd207ac7ee41d983b238ba9f6c7b10f0d3d1e283855b0daa4c3440b886b2429392e88582069c6f18a424e840290cf1b444334e2f9c5e3d1c71b8fd703ea392a7a3c1e303e207bc7284e3783d207ac72f4e2f9c5e3d5c71881ed1e8138be71b8e2f03e63d1a71bc1e703ca38da9d6c1e303e2395a964c0d901f948ae8158e6903da3f72385c0072591138601f84d18ba244da1e9c009003203ba1e7d3ad0205041625583cf1026207430584e10eee215408283d30e1512fe079922b256d0f4602083b8879f12ac26884bf07a204143ca877709c2217c1e743d187a20f6427088530e154fae29392baa40f481c2be43f78ab212f21f3c3f707ce13f29f4c5e10bbe13f29f3c55309794f962868ce0a7c7202421353c588f610d291fd3c527c648fc82a53e384fe0a0c7c053c59f324f1484e47e18fc220729f0c57706cd4f7e37486eb14214f7607a8102a7b7155c95d53d981b603ba9ebc6d30ab22c4a25dc3970975216e42d91baa7ab338c60e8aef236b1cac36891b4902b1b4439588150add4f4e37486eb18454f4638491c30af94f3e37486eb18511c36289882516221c3426f8102a767144c9d953cd8d86430a9e5c6c121854ea600481dca3b3156c36a93a923b24f260798aaea78f156c9d453c584f6416a9e1c1d50b614f063f0887c90cf219c93d53bf8f821f329dec3bf090a101a9ddc33901ee4ee62b58370a76f124406953b5822e4dc29d9c55726c31b449b092baa7630eac07691b6a75f0b1437b9208a55b4ab443853ad962220ac86553ab8a3e18941ff53a981ea1b548ec53a7892e034a9d2d1ed0f454e8e0048078a7430234011539f86ae0e229cec6d125f545863219160a7374c0c22253998a6e161a9cbd25d104d4e5614b87d90f294e4e23f845ca7230e4c2a743cf879e1c2a9c7c4b9271b0e5421a538b8aa6)))) (q (q (ReplayFast.packedGroup 6 0xd244fe558980c6431aac3c359260d56161ac8388aaf7142c95d882b104a2c4497d4af195e23254ab3882b104a20a48f6850b0aaa4ecc60886d124f61c2461c86e9160e3272abcc5cb07a155de375870896d311c41cb8b690af92bc6abb8af70da2144c2ae92bb099220a44158af123da2094588957b24f64bec55f80e32af155deabb813314c1560e2e493efa8fe4fbc32e55778a16157495d882b162255dcac0c0e3253155fe2bb873922220c1aabbc55d0a164aec41491ed2af655daabec6d126e955ee186954eaaef04cc2ae850b257620a48f6927b2aee287cabcc567105d55de2ae850b257620a4305930d14b555d60998a0caae7014c0bc5571a6961b741378304aadf44cc267556d88e228f2ab5c1c705c555a6a8b856eaacf15549185565a532558e8ea923085730c74368954f05721c1aa6ac30f24e5301619c83331809496ea6a925b1585558618e8371161e1fac29793d7a3da0c74368874489934f5c26f84c8aabf19bc92a555da37a0dcaaadc007001202caaacd3030881555e8de8376aa9b0c3c8f3528181e61ba41a0928101764814aa6555586822c3c2978b08aaa70c448f352818fd24a041b844c98ab21322aa8c0eb01da008a940c51310a61e54940554f8da21d0aaa6c34117132e2429792b6a3670ccc86ec0f329ea43748d9554b85721d0230ec6110c3a48eaa72c391095e13f2a6fc4ad07a54fd600c84b327e939a673484b71c41536e0a48145057940ae27784b104f20af2787d023205612dc787525b8666536a387c50524b50b8643a87e505c11c1e38384d50e1d5156374855d0da20c748ed4531822214c245bc50528a922d645a88b700454f5e28980e927ad12ee2ac84baa9b70cbc19a8ab0a9a30514a6854cf828a536aa45c185291547a636a91e8a99b15749fb52978a0e4a5a9b5c51326d52e1629b8b8491d703dc475510f8b82443a949c509252521a636a8868a097190c8254b4d8676533a593cb4d164d52561aa94dea90f5394a664cc383ce521a650cca11985472e37791caa5b3154c96c53e58c8652529bfc51327c94a9e28992a68b9f173c9bf54f9870e53e28d5c5dd235551462b09450a9030174a4054438076510aaa4c5691705551e28e929ea61b141c98648438aee210a0a6c13b029955160fb8838aa871b0c2d385a10d161b143b452ed8a02154c976551b8a2a546aaa0c4990d15505e22f845d078e505a2bdc57b08ee20b442486a4aa7f1bf437c923b243a1d928b8c4ad22e154f623583bd087d2e160478b84a8b30e3c2d6859b0ace5162a9dc40d290554e618993f6aa6f0e3c1c98569092e10d28f1c6d523c554d628c9426a6e30c9408b835926e154ce43a9531a3da1d0279ed1ed2375382e28a855f23e9126e1c783910b46166c28d849b07fe100403a862e9b87382c6e18187031a3cf2a2cc6dd23e9515636793189f97124421a4fa58d1211820d3c1a702ad3e4e337866b1219382e7058fcb02fe3e4a79dc55528b13706a2a8988906336ec7d288311e7606246e0552f869a54b62b7896b89be04aa17cc2f90a9d256e4b5846708e2256a4b5c96b08d62562a95c55508ce10349f1938aaa53122ca93c39307224e227d2cdbb1bbe3d740bf8fa4a7570e3c1c893aaaa4b1464a91c5670995419628c84caa09707dc3304f73a0963dcc13d9064aa4324ec1cb8940aa3f25cc4b48397130d5476a3f865d0c7e1d8298cc55b263212f28efc48523bd546e2af84caa6ff131c1db532d8c2a4cb23a5c51d0de64dfa3a1c7430a4e1d2aa8cc9dd01522742a8bc5270a5e490aa8ad4fd19e5544e6a581e91ad5544651183451421543e2ba950d800e002405e550b993e19d464454898292051c1844cf5809a52223a8c13d0ea133ce6798cf4aa13150429f857729fe0c12a83d2690c0554162b58374aa07352c0f58d14aa03031405c54ff85460d92a7ec5e302e553ee0c581f110e153e62b980cb027153de6ab8d1503ce352aa7ac111256d53ce2e381af0076055aa74c1a329d153c603494918efe1eca698c59f0cc133ee0f3949084cb1ad41324cf399e633ec0c48d3099e7062c67954ef8bd205daa38c40d0e5651c26a9c03122e933d66958cf5031a354aa76c33314455326a648ad2a9d70d345fd54e98bc6539e0298176a9cb52fca72835506962acaa72c57715a60d2461e4cf3831e33caa71c5e902e5537602c8170a97f52fca6e54e186aa30f2a6fc34106a62e92a6ec57729ba2efc1a08a94a9bb15dc1998335153d536e2f194d09a7b014c0ba4d3980a605c2692c05316b3178c0ba4b4f969e2d64692818b1a792d660c2817d1a612d3e6958d53030234e25a6c5750aee2d3459485750aee2d3a5a6c66d0cd62c8a593c5750aee2d64593867516992d3e3378b4e965f536c540834f165d536e1aa835114e153661e684a0a9af142463754d586820cec19a8aa0969f19b45a754d38f121ecaa68c175002e16c2a67c353068e2acaa66c57717622a5c1a68bcea997012ca5554c9868a30f2a63c19b298b014ca61c5e902e953062bb8362a97f15dc19f833d06622b0a0b3c04b02cd52f602780bca97715d42bb868ca9731eb441d8162a96f18ec0e654b58d2e175c30254b3809a08a4a5554b1844252aaa57c053004552b658e8b29069a29ba8a3c003228d52ae2ed8164a9531a4ca3f54a78ca616c2a52d117227a) (ReplayFast.packedGroup 6 0x583ab15c23b06ed58a63678744ac4f157418f962386e22c3cb10c7eb0a5e2c32b02c3412c4157e62a58126a72b0ce4079961d272a0dc28e4d60523914e5637580f32bf20a2c13f9395284957e637580f3254657e4af151c9a39203ccb129295867a0ce45d551c981e6144c4178c0f0dd61574368870910a6215405d87d923da2f241a78297136e4a5413e91c8ac430cf45fa5605ac42581407996232c4b1574ab05623a5020cf45838bf4ac435884b024b89817648145c456218a2620bcb108815160e3262b10c82f160e587e64c83551791587637585130fd21fb43ec882516220a5c95182850205586e24390e6ac3311a4054955eac2f1a3cad981150a9d58561258206ac17582c61b834118c9582e199834d193158164179605105e582ab09c59d0b5e1b72b08cf991e620a0482d560f8a9a049ab05d60b2c1b0cf41998bb8ac17582461b56058aba5812b04c34917910b06009816901f64484160560780ce041ab02c6d12c0630dca7a93a524294d462ca9350ac0703ccab055a991da56a278bcf171ed641241408f1eac03166c2d686dcabd31654af455ff8b36168c3164fa58b460e442d483931f492c4e2828b12ab5756ac61455fd872e310aafdc1f70cc557e613e9164abef013c05942bf857e0adc37d82789ab334dc69182811ab14cae021932aabeb0ecc1d89133007a17140e155f38d521d82af8c03f22b557be38488530176481496792b6abdb036c13c55d389c244cc70555c382e205cc02e91b0ab6f145491092e52a3556ce04981deab530f0c8b85533964e35f293bc143028e081a936c27b1ee927861aa83531755188e0e1862313c145160a4826d2289434e13e904e93c3070c0dc85e321a520be368882e916f2c5c2e5854f0e7a1972417c13713c2570c41780e30aba1c0c93b88b70e621cac936953328922c1cad95533aba6420a93bc9e12ba64764ad4526d8a263164599927724da4daa45bc8b70e822d44435882526d53f4608b8739060d278609b89e0962f172c320865c93c3570c07580ed105e1a4c2ae841d0e0657b44f082d102422c5c1ab9533215a0e1c823915d247e0a747e88211208e3e640be8b24aa671a4c38195de962f1a4c38195df0d26572413c915d247d278607580e30e060b0c4f08b17064a045caf7832d06b254cc9e795b7185157be98d95df0cc657240fd8277247d2c5e58b8c00abdb1c0c20e882f0d26577c84155eb8c861972af4c59f0cb9579e01f80eea6c313ac27482bd29b64d82af2c6bf0e7d20be1b4882eabc703cc4db55e18b2e169c36e55dfab925082aeac6bf0e7e165c9a55511aa220d341a989feab8f013c03b55338e5654caae1c1372b8e570c20e87032baa577c8ec838306fa1b44ae48663215a427479882d1050e09f47cc905b03f6173488d82a1024e5474a0d8b8aabbf5754ad455dd8402198aaedd067050e3dd2aecc2b7057e03e413c55d7837655cc0e155d58e06571c36f55d38e061b7a157c2b1055e13f2ae8c6ff0ecd573643280bb29e954cea9992eaab8f571cae1841d2b99573e272854eab9b159c25687032b92572c32e86dd0c8218fc8929127099e1394899854f223648faae5c5c90b96133aae4c5990b4e1972ae3d5c3083a57161948662ab870da4349882f826e20ba298c5710a6120be417927f2b86503aa37c40d08ce19d4a378754ab87038c2aa95c18da255eaadfc467286956f61a98814ab7703dcab391d5284956e62e69136ab6f03dc4db4b1781ee1bac58b53f18da24fc293fc82f2b6e49faaa5d54b0e114cee057933aab6f142c0719567105656c65889298ab1b074c183527f905e2bc420e95b1064a045c93f958709de048cac6527fa4fe20baad2c3210e8549fe07195a50dd249faadac5d122b556ce9708ce2ab63038c099855d143a278628989e097172e2c1a6835517712e2e5c58c64902b1ba440a49e1a4f621b48d69298905f20bc4f0940eab4f144c375881506a22a6aad1c343153527864f0882f15e2569cad155af8ace55be893956eab5b172436d55ab869e2fd2ad3c117064a0a4420e87032b4e561c277958d0ace512436f95a98da2420aad3d1b52b4b04cc53250c98f4a432230dc6810c35568e3ef81331439278641789e1281d56662b3854ea81f04cc4d749e1905e503c09989e0ab2b15d41df917093c3565419283292b320d6c37f8767288a28744f089f7038e0d247fe559994ca218450e5595ab2a2994374851313ee0d5440a55978ace5076a0e9124ab2b0d6c5838a1d13ee0c5c1a490888753449c8db83a92b2d503e0998a0aa6c305a40114b8b86922fd2417c82f0a1615549b0461b9086503c2a484150c362e2a9efc35921c520be0998af127be56542b3882eab270d24a7a482f8a16559c4158825105247b42aa86d1242a1c2437386e92b26288c192882eab271b441ad9598a7bf564c0998567095a559c4158825105247b42858555083a1b4490a870913fe0c9408b958d27bd56868769214a38b1ba48e2559f8d221aeaacec6d10e0d566e07486d307ed565e192811706ae55c2acac6d12ace566cacb9594ab37559c41491ed0aaa0d6c37f95998ec61ca43a05595aace20a43059594ab2f20ac412850b26e956569868a5eab271b4438186df2892420aac8c35b0711563e32885b0ab1b15dc1ac873921c655fc2a786790d02106aac5ca2329ea)) (q (ReplayFast.packedGroup 6 0x18141ce85f58fee20f22f9c5f302660da42bc872d0eea17d409985f30e5a1dd428593db10562c44412882923da182c40488270fb20c941ac93b504ce1b449518a0508ea4c541ca930d25f61cbc94980e3236e280a3bac775276628323bac50b27b620ac58888251052182c41387d9064a0d649da82670da24a8c98692fb0e5e4a4c071928b14051cbe0798a090dd60a5c1a789f48e5b2c1c2f9c13306d215e4b2685f30beb49fc52445f3ac9a04cc9f9850b27b620ac4128a170be627fc3e992a3254e56ec50d86c90bf2038c8938a148be7285c44688910da20d6c37f84750a164f6c41688491056209441491ed104e02ec2ab80f306d215e49b593170e821d0c29787290e5e545c39681290ed219a434e86a10be617d410b81f30ee959369f9850b27b620b44248133143e5bbc050964d143243a450a85f908ee5bb4a8b89eb0456085c35156ef8a164f6c41380bb01e604a429796ed8a164f6c41491ed0aae1b443a056eb8b025ba641491ed2dc95b9e1a49242adcb155c93d54398f4e02ec407882728721102b71c57528f6492a221c7610ec619a4196943b025a14a4296857d2652110ab70c6552c71492e2d88e4524955b7e294857cadbb1bfc1ad8766adb7209c969543b8f4e02ec407882728755b66207847f27115b5e2459388abf357e421a40e184da0382b62c4772d895b562378c6cada719d45e556d1878a13f2a37c55528dd5b3e8fe921cad9b17c434e56cb81c6133aa9fd53f0ec55b262a980e90da655eab63c47708ea31aab62c46b190d5b0e2e583b8ad83045ca4456bf82a61eec07684ce8b9f01042e756bd82d20182b5dc23d06e55ad623b96b4ad731e841b956b788ee1602b5ac82728ed5ace25f92990a52558a972c4cb25ca48d2b58c3bd28ee209c4069324ad5f20bc5a3534da69a1fc2b56c03f02a55aae07b8339025d2e8e19c8ba2980b0d0460256a98306532ab53c149028e0c02b52c03f2b695a8e1178376ad430cf4913569f867a2ecaa98c55b2a610f7e1de846507bd49f607b834f24f95a762e585c923e95a6e3689576826311b41de80a902615a662e5865ead2f320c0548bc6ad2b31dc1aa8bc0ad271ba41aa9568a4ab119c0549254a71b1bfc1ae921d268d31561a29242987f30fc23b846b18a930fe61f846f1889206e19083ba8973473440d857d0972118c9c65691a4f62fea98bc5570a1649fc23a857d262e20a2098c3490cde04c2372c3bd0dc958c62ad9630a32b016c8ca52438aae490aab2c5572ac945a6618916919015a3e95082e28a1f1b3c28753158aba4c52b46c86b0e854ce699c8434ad17156c367921e97470cf45d1568981c61c32b2cd65910515a1e02c80b28f531ea40955643ac861a0424485370a72116427b8760a67f119499f56858a164f6a9c7c40b271d5a0e276854ead030e8c94595492b5159fe18987312aba1d12ad4d3b12b525542b3ec5c9269559ee8f48be8acf3155c9e8c50b27a159de19e823924e159d607492e0aac303cc8f452f9863a1b441b887ed104a4be4ab08529161d4be626b92f8ace708f43505671847e0dda287c4730a1d59be3958b08a5bf119c96f566d8d02599aa75c35329d5143e2ac83970bf2143aaa7c31d2a9d59aeb2e854eacd32fc43408be4accf1bfc1ae93468c6f172c1d8450f8a1e18dab32c35f0ec54d261a086e92aaa0dc426b93490fd9598e2ae831f0e8d58de2ae921ea393415c79482811f0520be41782b9239120663b887868e0b146cb1b463789722064305863710aa1c12884d1090e11597639c957f060e5956326841aaca746fc09756399c8a153ab12c51b2c71580e05d8522aaaf0d049754815863a1d0a15cd603102a595415c95572c4a158c3fa8135022e03ccb2e9662aaaf5894b328135083a1324aab89f5047a594c19389d0accb58942b187f5022e03ccb2ec33d04720dd43f68b11284a038cb2e9661864e049ab2ec41d0cc558962b187f5026a03ccb12833d13f1592607181268573592440a80f3026a597415c565f853e13f215cc2b913dd5926b2a88150e06597c16796670ac6590c09a96612cca02a4b245667826a4e545065665826a598e9ca89e8a443145491056618ac6590c09a9395140d597eb018b072ca9597619e9624acb7136c9265655acaa2052b2cd1ed0e855956940813501e65954b125657847a0c6c1bb5655867a27f298bc80923da4c5ab29c563022e1ce42b984ad0a9e146c37f835d2c721da4abf83070c92106aaf1c34f179d500608b9652902b2054a009603026a045cb2980e30da22c1c50086eb2bc5594e2b18126902b144c09a8a33102a552e1aa89eca803580caa58513061a04d42ae86d128022c1c3758a00aa9704d4289954aaca31454b27c1212249552e519855d0e561ba4368954aac9b02a44f5564b8dd25552b24c0b91d9d591e3c2877aabdf144c37483412bdd555e18e9556ac6b4f5c42a5557aaae553a15cc5f90571580eb1a81350aba5534b01833d13d5591636895a4ac871a042449641a20a161ab1fd21d0ec158f637f8760ac770d245e756398ac658de2418586ac6b04d4509855d022249ec43280bb256e58ce1a489ecac6303a48f1562f8e561cc461e5111a222218ab16c0f72c4d1ede3a8804b0f6d2e6e5cd8239047a2d825cdcbf104662e6a5a9cb5317e208fc5924b53846a08e45a9560f8a72) (q (ReplayFast.packedGroup 6 0x4974b6d56538daa42ea901c34124051366096812f0a5e1362af1c117064e51ca5d7c339067a2ebaaa1d4952bc6305296cc61307820ffa93fc0a90885499607492d88adb209ca1c880d0ad92dceaa190c296bf03dc054965306e1206e2ab8569022e206c2f9850d246220a4419860b0fe64c34b93813316e65a5c932956524fe038c19e940b17d6595c5af53b784de4cb2932c81b0be615a42ab92311052182c986972702662dccb4b92650de620b4424882b162247b4413880d017614340798c8f2e460484b83852f0a56545c094832d020e02849a380630cd25c4463793b721d208bcb7b8c82ae2311dca9e86a1190608bcb885265822e32449328b0718415a5e2ab92311052182c986882b162247b441380bb0a1a03cc39c81170ad2125cb9286f326661a045839307065a545c09780a12e661d1418e9696ae671b24083806301a6095c35782cb0e3d5c96648927f067a2fb25b9c557246220a48f6881b0e7215dc08b85692e4a0c340908b72ae47045ca7dc50d2e454fae313872492d702ec90287530eaa14bc4b54cf18ba21b8a5b8c3410fd21fc42b59205239a4fac26c481b903615e41b481390be65ccc2b4811724fe0d04932850d01e60c749ed956523d220ac41980e316221fcca05810706ee018c6788b7119ce08f45cc4b71845e4f6c41491ed104e02ec2ab8341095a419426683af0d9213445b887450a5e1ca409480a101a610a42a78d631a2a34dc38b82c729f635e2678ccf1047a2e8293fc50d01e649fab99c4970a1a03cc2ab831d27b6209c414882b106602ec8f68b110fe6041c1bb8063045e034c05081290a5e1d1a2bdc5fd0af55cc68ae8206ae5f1bd4392572d81b6579ab95d32d03855c868ea8100a9071724371481b903614349ed882710524814305930d2e4e04cca418c8f192641445e35483826614349ed882923da155c2f997210ad2502c1dd9483193e1334b94c6c92b49520e2b4872b2e0d4516137914494db1cac3a3481bae4e54dc099850d022e15a42f9855727b6209c414880d0c1647b49869725061a0484a41972b14da324c395881a94db133436491bb12a629b46455483ae52520c649971b178d520e2ab928b099a1b248dd8745179e31dc29580a929055c962869724ae5725346488a6d19115ca664f8bcd2e370d54b8d57278a1a15e409c83252e4b045c2b49723824e5c860719564ae3f12cc2588276ad770c7cb5d5265a776499428683392d655c76379929f0e3a189c16552b981524ae2b8dc72b290a1db443d84d72e3347349ed476d8eda5212b8bd5492aa14eee28693ba8edb21ec054876cae2b1cac3a957098f2a2c4405d882b2e1111069948440ae270f1422d56d5963e02a459d56c5adaa5b1463956d588ee5b52b88c48101a55c3e1aa866d2e1b545c3a9887b2e1747348e39709a46214a495b50d98dde4362b83c117024e0c343a344cd8a321332b82c62508055c0e2869564ac9b019c963467b8e7a19ecb2656ff802e00741c880b308b55a46079812ead1329acb2d8a0ead0714349ed565b8aae143495f564d8aea103c23f968325c55916233965aaa9f41dc1ec907e976b0cf41998bb4a73b028c3398592a283142c9ed939d105517ce2f99140a5730cf40975261ac1e57ca8a0d1410a164f6c90bc82923da553a8a0c50b07524f6c4158825105247b441380bb0aae450490b92b90dfe4984a7a96450ace5932b22d5172d224ada930c5572dfe0cb41a486d12c9a1d8c2b387290a9a498290bd1410a160ea49ed882923da20ac5838825242e1b4495196c91819485e2b386d12b4a502c1dd51418a160ea49ed882b104a20a48f69217022e59148a0957d2d115b961a48bfaa42f5b9490b8c3cac8b0c9cb2283baae030d5497556ffa4f62ec2b7ec0f30f515bee2098094adf327acb79c33d25f10c4618896f2adef11bc3505391895e4e42b7ac1ed1fbd5bce1198372a24f1a0489356f181c64fc25b9c4ad22be2dcc3a156ef81c6502ab76c5e70d155b862fc869cad27155c8dd539d81c62c44412939cad231b440859261a4c2473a40dc65910361d1ab44c82b162220949ce80e919255986207845cac9b5b2461a45f381c617caaddc2cf28930c74834540b822e59829f8c0f328494e4e39893178aae4f6c98ad0ed0e8d2e8e1998ba296e32dc49ed831f2cb14ae6b4d9690a4ff15acb59837124cb038c930c30d024d485e07986e90a16155c368940b257146de31483fe87530ea43749264a24f103c9c94a6d895a15d4207847f28f65b82448c57514d91cbe1d784ca8be7142cab243a9826615e41b483a90d2649fc2f98a4d0ad2142c2ab93db104e02ec90289fd0e5e045c19286d12c9255ea2f9c5f3075204cc3818891022e0c9439c83592b0e4f7c9da830709d21be433c827721860064acb81dd28923bc612895849123142c9ed882923da5b949d989fe911b0d241a289e88be70ea40998b070dfe0d6c3b387630cfa1a0405c872927e227ac449888f1432155c368923b015255ec8e78ef1050e174475243a981e60ea42f981330a16155c9ed882923da29a437486d1281646ea1d4c5f30266142c9ed882923da155c1d493b30da2485c50843a98a164f6c4158825105247b430585570e061b4498692152af6485c9498a2301c6297c1d48a408eeb142c2fc96b708ee20acb4492608e5f5a4cac98a228e5b) (ReplayFast.packedGroup 6 0x304428693db105247b4305831d261a307c55695650be6038c61597c18a325efe89297bd8d921d0a323c64708354a86950956aaf77044492157b9abb620a2540d7b906920d2c54057b994e60d5459a57838292051415b573f8b6e5cfa88bc5db0c760884bc1483590761efc88b858d10695ede0d986309dd73bac77083d91b3d3ffe70790bd07b242ca6e6cfff07b23732bdac3d91f09362e0158d8aaf1f19b4bc796a0af6717cc41757b18b821972bd7d09b1ff208847de52b186264ac2bd6d71f21861b142a752af9c5e081c1dd431186620c42589d2af25751b4e3698b12a5f71b4497d57aba26a0732bd4c4b104f15e9e11c89faaf4b26944178a26af371b44bcd57a38da21b545794ba397460cbc550833115250cbe197833715295486a908936a247448c04e57a187b2526a961c5952585446688c979f8da626b2bcec6d10daa3242bcdc6d51305339636886d519c95bb65d88a97068a2e92322c4fd0c8a5bb2b8cc6450892106a5b0d71916c15e6608b82fb22215e5e28893dcae3304d44e855db8c164c32ac6cb072e9e51143b050fd8bbe4fa487e83b70a3218d28d0c6310c5e1bdc8d04f1f8a064c62357c6af2f09211678f88452bb53d8e1448f62a88709fc82650499ed60a0c8245053835244ba52ec02302325632303c9f9137116d63569784804f009c2da83d9096e0e7c2fa860694b300a40b39183218128ae08b82f3222107fe0ff9442859b0b34ae14a09901a481492684db0e9d26b652c8a5d141228ac4d685f320a55b9e23a92d2a86b1b8c3914a5fae3221b252cc9ad2dce50d452c8a09145627d48e98a5f2f2b1cacb9256e7a86a5a0c52c5435941204dc51550eda1da50d250dc1112dcd27d64d689f5143604441a48a091456490c82942e184d20b84954556b8e620c64ab5534da69a0dcabc9c5572f23143490892ba96e3136c2234a5b8626293e198837094132824522c36902712826504954d135928264d68a0914be0d0452292f914b929162b18a0914be1cac4d6834113ea291443e87f3149e5a8452d4a4f8ac60f842448a4f01e61db2522d21b290a296c527848907c1282650d8a0914ba26b45b892f894131ce44d6851d0de65d0c583866913ea282407b979114b6212c3408a45149e02a4206930508c65d72bc8c9ad04725d7423196a1109f1fcc42786a0af1f25ac3f4578d91de16c2bc5c47d2cc15e2602f8174af0f0cdc1b691bf2f015e16911873526654b3e2ab850d269a4342958c23906620dca8a1c4b126b1414e09b8a5896e30cf44fa47a18fd22dc43d092051eff1354967484d8a1211dc352884d239a5ada7b3c0d901dd3d961a0896b25613c962af919f2b6d3c6e2e0871e9e335a9c39c86ff060e450c08c4eff8de61d9a51cc5e322a5271e4e38067147105de27582a902ed0b3615482cc82ef43d40bb805d09f933d62ed817d19e9099610182649df707eca794ef79dee414c78c828904f63c6a77bcef71df63dfc1428f649df709f41458f669def3bdc77d827f1dfd3c668298f1905063c92829c28d050e0a048295491805652440344793815a1e4c3e2578382ca000c0e6578181525dfe07b812eaab31a04933937ca5e703a4979930ca8eb02a419e812d28ea5562bbec29b04e55dee7918281209d5de60bf81891f555ddebbb97791e0209f47b45779850e09ec78e57779f023c9c1409054aeeb37ec1ec9090aee7147c28e84a893f327e411f89ecaedf0024bb7577195de20bc662576f811a5cc2a48d49102995456a8a95c2acf31b44b3c53e3881a119c9f192d2aedb21b48e6938aaed740d47e18185030605f48548e032ea63e0abb4d76920861a5482057698d321a5c85b57678d8209d2bb2c0490fef009403447518b6e1d441ce87f70f715d8e0d88076a4db1ce42bb966aa09b41349369066aec31fcc1b8575f8d9e57ba9c0c35b0dfe14649c0422d82be08b2b22d205101a19d4b22874eaebb1474badc5630b0d5d66321863f060d5d5e22c845d078e02cabaac6e320ca1b72ba9c03b02b13bf60c5948e9c4f01341098164806b389c77e8e1d006a38e277ec02d00623bf2ba8cf551ee2061479a4ef99df20a147ba5355a3624d5214cc6ef05315d3e32581daae9b211c426880d239a4b4c2c0852509a610faba5c4ad09621b8aba4c337244d5d1e37f8768ae8b09b414e8023029e06f292ccb070dfe077c32587608eaf04bc09684dd09be14b4297844724b21d5aba1c7390ec15d0638b85c326a218cab9fc3d907395cf617a868eae7707ecadc51e380ae016c27e870b0a320b3a78fcf1f1e420a2477c50d1865e43428edc55b0daa478c26a91daae730c74b9bc34106e15cd6321918cac3b03d4b0e8370ae670d0426c56df8c3e184c91d44d9a40a02ec26c543b825e04b426b96de888b1e9ca1d880f09a61112ad9c3491799557e19e8bbca97f005400d80b2a3231b6428c9190a4b711a4aaf4c05980a496a5c2c54b1709443e28f910ea7cf14049f353318df64cc258bc42d162d12ee28184baa90f52fca43464d8c9a56ca082c51102094bbe2ba92eea5f7144c97d55398aba54e2b4cd699086956862ab95a127b55c9e36086e2ae4b155c286882b162220a48f687410e8e0a2c94c52f589ce4bd2a97c111240a02ec399952eae2317a48c750d981ee4362b83c31d1ad15bde05489fa975b0ce419e8bacad2f))))) (q (q (q (ReplayFast.packedGroup 6 0x248e7fd8fc1132617cc1898731071e473c36486cf1d822322456c89d1f82264c7fd8fcb115a0b5c1c787310626473c36486cf1d8227d2456c38f2a6e38dc2f988c30a1656fc49188330fe6209c05d808106ea22b411a88b29f973fec4c984991f9654dc58c4fcb9326228424cc13509313b0628b942689330e3c0078391002e146c76084991f953fee16e8fc11ff626344c98fa71306432c41380bb0102234a7fdc2dd026a229a58cc8cd105e25b24c9cfc116323fec16e889d2022258c4c9898908d61cc42ab947727ae20a2808c2dd113a40444c6896708de51dc39883130aae4c52808c2dd0e620c4caff86d12c0242fc8e78dc09ff73fec7e04b199f822c647fdc1352a9a221258ccfc11ff6258416e8b1912cd3fee7fd9011113a1554206846b1f820b7481988d3022251d448550338a1240a6b7495bea02322747fd82dd2022226c44e82dd1ff6404444e846b0a123f0432c88870b0220cc3f9831111114046235855728ee20a48f6953724f625c27fdcffb243e25b27fdc2dd131a20bc4664fcb80ee10027e0c8971f8204d44a24fc185ba22fc2f989509f4f145ca2c4f218d9e250277cd51b09c2382a098c11102613b1e28a94589d830e3c1c8851b093246da75ac51f05924da25b4c50116d125763649534927b26044bd895c85bb24f416e98371d6a2284455850d0aee1bcc76082c511162214c008111068a1464556caad13593b0616e8eb5115660dc44e88851142143476088a308de160441380bb2b262222760c6f30a1a482444488992b2602a41de846b28713ad6099893c9cbb3c84a1f82831df124f6c1b893d113a251444b8e5d126e11ac2ab88fb10ae22fa72ec93d306e2514286889d12f6252423785570afa20a48f688af1cba24ea457c38f072615a47e542dd927a0b7445788be9d5b209cadf48af927a0b74c1b836712890b7616e88b305ba60dc4838367869a5eea16ed8390e9a168c2d4869105ae00740ef889d0cea0d2c00b80bd06ce22bc76e8eb506f20dfc76a8ec105ba082476382ad1d5922be2d482d7003a077c054900b038e087c10688af049e40cc7d38379055a40a416e901086cf16a400e81df0b46005c0bc83671dba3f0410f8ffab0732214c1b88a106965eea7b1d04d1ec64122c1bc93d026e60d609a8896a43f54dc4504975866a25d2908c499275547ae28e884a92f712749d54979862648449ed49758e6619ac3a9493daa9a24f44668135110924f6398838f0aae14349ed882923da487c364953530622322491c331116523168f593da913b231444e893d12ea25ec4bc954d124660ce39c982f8ae6158c08b9390a9cb1bdca724975b05e25d4395889d127a60c6283831d2c6160be4bc889d127a0e3c70586c9063a1d0c44e893d306221ba4bcd82f12f6227449e89790a1a4f6c41998318fe65ce4462582f918a03ccc1789230e7215dc08b93910ace47a44ba582f918a2274aa6893c9eeb1cac4344f21a87e3c841408f74a9cb15cc28e94e4aea706bcba943cf81d203d41e7582d86a2494a44ec133113960ae2a2853f09f960a6645866f179d319e1998c66b04f15842c3558f8cae563ac12d1492459608e28e871cb0431744b9355b5835656d2c0fc6630c7a197c2ca85cb245e1a2abb6c5572eda4e12c0ec20120a5397618b94cc9c9f56d438e4e359cba38d40f18e4eb037473497352e9a7b61354974580f8a1a494aa37cfbd29c6426a504c66b14114aa611c980ea19f0d44a374347a55221dc3ee83470dde433a43cc879101e4cfac0cc13513cd4fae37b82c727d5605e37b8627058e1c92867c0f5219d605609b83baa6ef03dc9bb8298a7d714749f548e991d2025ac09c51922496046234872b14da19ac5048864a94b175ca52580f96061d4a9aad42d09a1455e8ab9354b01b276c23889d8b0171bdc27e430386060c2a692c1a31a4949ae07b926a8a07156c28158098dea183439258078dea1bc49b9d3730d75601607a8858b00709e415d573f80565cfac00c017004203f4a7257ff8a321c927cfcfb103163e7a281c50309795ff61a79780a7071bcc77f93830ec55fee7d08eb7043e3f5abfcc57729c6570c2a29332897f144408884beafef0a8ca7157f5807203babf9c0410765475e8eb84baa4d709a4088831724d55fc62429344a367018c8d956bfa29e5afa615c0e9185547568ea93dcafdf1704353865eafdb0b9413a47938c7a1aac54446618c7a1aac33041d18112089421c879303a15fae0098278afd30784879542f8aca50babf3c1e102a700ec0a957e580a201da0cec19d24915f8e0d9871705a95f86177832aa307460ca6551a98d6a46a2befc1b105a9069e01d81a6afbb00f49ab57db8b4e172419586e30ace045c8a457d989ee1c72bebc02508465cfa132c38103660992beac5a70dc55f4e2118a34afa3173486295ae8beb17d430457cf8b4e1992be6d0c509a21b8cbaa84c128595f2e3628278af935f2466885f315d15f2609a8a4caf8f146491a57c58a0e58c2be1c5050d9e43448839576970f03d45c35575868225aa9ccc51b09064e649a255658a3e1bdc1639368a6bb4d740a64c2b985612eaa17c043285d4a7608883130f512dc62958b70a5231bcc9484c2b9026203499f4c258de64c1a17ec2fd2539307e1aa812c98232dcca394aad81d212fa506ca0d155a04d46124aadaaea) (ReplayFast.packedGroup 6 0xe2c495444580ca17cc07843998cea0cfc3aa40f181e2227403282dd1176111446685570a16248c2be882b104a127c4618827101a126c08b8703072612bca2c856709ca145c2a788c10e720e6499f449f8a1623c4abe88d689374b6c4644445913a03c446688d108de019428582dd11760e3c0078021003a005c2ab857d104e20ac902882525ee235c2bb8b07116a1bac3e992a72546494446485f10d92230422292331e65111600780210722007400b88b501fa1bac8b89251118103c603287031d8e019416e88bb113a23243678505305e1ca439c88d71f96207a032c065026a03c4442443d863a37ea078c065026a10f40788896887b04dc03240f180ca0b74078838b826a224a078c0f1115a01941c5889d087a1a4c2228135115510f61c7800f002e2c1c4ca91eb24224fac4b9896911c601f423280671156127c880951f1c0903c61a08065115a0e2ca7280f1113a10f4395876d111110f609a8064871701941c5843c888b22b42d485a30de61a2cba1443d826a222a1c5c065071610ee09a88888717005c2d18179003a02f419c8369115a019428e8573113a16a4054838b06be077c7548eb304423b7434886f330010e2e44e80a906720da40329833002e168c0bc801d017a019444e85a90d220d9424d8edd1d523e4c10a822102be60bc4ca8eb91d66238c12690f880cb019445682dd113a24ac1c5899108760d7448388cd123203dc05491d3128a1ce437988f112da103495c87a7101e58644c4930508c611949d589608877019416e892b115a0e2c6128990871701941c58945026622821c5c065119a22b444e8341071e0c741c5897f0ace419407180f32e7255543f684d52b610e2e395855b0daa482c4329205290a241a053c50d2e92483ca1940a388ce155426a84db0afa4ca49264065915e22b4032843b014623fc44e896f08de0b74490866f0eae50ac4b980a90de6599c9a38913065a029a051c8ad115e019421d82dd113a1554233859301464b4c413880d2c3223da051c8ad115e01942c9843d0876474c379889d2856599c9a3832d0145029e22297808147119c2aa840d07164b4c9f18827105220cc05d880d10121fccb0c842511f6220447980312d765aac29180a7014604344744593887a2274233855508760b7449791d312924b4c41380bb28562424b3380a92d56283221ec89d08ce10ec21e89950eae242221ec89d08ce155421d843d25a6209c4069619121910f648e889c88772344461889d087a235c21d866f116510f648e88d0887710ec44e88c30aee1bcc23396b11182147cc00443b8b52168c468889d11860b7445d868b2cce3f02032cc3f115e22b416e889d12f6256c49e8ffb00ca22ec80883999f96235a032c89d05ba22b44578c3f12f6256c49e8ffb026640a4808897b0d260e2c28680f32066164c0bd887f0eae19cc33883412a2e1604b859709104e20a4415887b2e66480c40487ff2ad2029c21e843b0a52043437688fd110223fc083882100ca0f741cc939c90ff25ccadf882701764ae4486459381e6164c4b9896911c6155403390c68b2703cc286838b0eae19cc33883412a2e1604b859709104e20a4415887b2e66480c40487ff2ad2029c051843d087614a408686ed2366237c46e887f1042041c032859307320f728d9c10700ce23f2819c9550eae23ea814c97b1242247c28495bf104e2034a9d80a911ed3fee4bd9029236646dc28496b11ff640ca8dbc97b202225a43ab88fca36725ec8d9493d92f6256c16e889d0cd240a449e91b391865ac4460493d92f624f44ac850912b622742d485a320661d34348503392e61bcc39c927f11fd24f64bd895b113a19a449e838f0ace419407192e7104e20ac4068b11264a134c94c493d8d2640cc40688272b7e4e2c284893ca06719a44bd933f24aa23f2814c921123e3ab6284933f101a3ab261fc8af187e22b2808c6f32e853fee3ab88fe9f9719d44594fc1923a235a410c8210b6e109271bc33706e930fe16e889d1136224c2aa8467187e474c45592d3104e1cacb2288888eaf02a433a8355088a1d5a61fc89d08ce103444b888525ce209c05d880d111202a499392b8923b1554a3848af915e221448e889d11125c6c47888aa923b22bc16e8892915f04cc71b82dd123a38dc16e9537115e247c61f9477104e3f0407988ba9f8302ec16e889d11764ae447b4e3791e238da60fc0a9183d38de44e838f072604cca9b8569086a206c23188d7117e2344335974d0d4208e44594dc18aca4192456c8ad11a527d61c78393092a264e2b0843492670d44c0748ad915a229c16e8933026a206c4c648f18e7215dc1c984af022e4d9a456c971113a229c09a898d0a1a04ccadf895111a6209c07980bb2572242a24dc67506a23b7216ec49b05ba234c24d82dd1c6e263408892430692242a24dc49b026e3704456811113ea264c95b87a30fca20bc4b6865911e255ac48349f593ea37062f988ac93eb38dc456882f05ba3f044fa8dc09f8338dc4568fc12b26241a7e0c7a5104a5672760c6cf130d38de09b849a93270d24483492388ce2214a9b88c2915b22b444e8513110a04d4a9b88cd2052230a456c49b026e227446688d108de142cb75449b924622b47fd89931f820b7471b88cd0936221271bc38f072220bc4fa851b0936226c24691b3080127d645088af12d9)) (q (ReplayFast.packedGroup 6 0x6cc0b3845502720d8c1af81a90aea047c09081250a9e1d7439b8735220a1d6c9cc85870166113c00d801d055e4cb49a98e5c88ab0dfc1b1835f2a02152422b963c82cf0dfc06295010f7a1a0c0b385c106c60d7c08e81230272441422a85452c7911562ba94512295059e3de811d0246059c1bf80c504c606cc13091972a0215d43e0836508aa051c04682fb05ea0754059939100ae0af448c86fa88ab0dfc3e086830f7a0314aad95010b82115409c811d0246491c2e085750a9e452c23e88fb115e5d5c1e2801b1c8911561bf8365023a0314aad95010726152420b841508aa5b0418488ed0df6036c09c910301dd1f063de811d2a020d7439c87c1061233dc2078d3b882a5ec267bc11d024615d4bd647c1818a0234059837f2a021ef4091811d0d061f042a1875b027124660d481b30b86242ea218f628eb7015c02d91050eb51f062ba87390a9e13bcba146838f7a047409180c52a0215d493784570bba22bc3e088bb0eba1a0cb6085c1249522ee31e86888f83031493788af2a02115c3de811d02460dfc13181b30aea0d7c1b1890d0f821d74a6d854f0b82450a3dec7bd0a8e14d409347bd86fe031409c837f2a021ef428e851b11760d8c88285dd222522ee062856306fe502c13047bd818a556c2b185890166015c02d837f04c254042ba84fd281624323adc75b0896161a2c4c0110036007489541cb8a8a58f4937858682cf059c3de85dd06fe0314a8081cb0b12444cb1281388f8313acbad81388397059c062926f0f79059e1bf816705ae0d7c06282630366465c45d416792320dfc0628263036a05ec13081e1232e059c3e08d3b1a8a072c67b47c182ce19a43dec37f018a1704a8087c10f7a15d48a5856302711ef63de837f018a09843e085c12a0215d42b48653112223ec1c883c500b602cc00d924b24760d8a47dc37f11f611623e0c37f0a9a045c58a41679aca0dfc1af82911232242c0628263036a05ec13081e1232e17040b3926f0bba162431681390a3637222c4d75d0271059e7fa8df91f763a0c04387c10f72059c2c4858d293246240e74d6586fe031413181a92a0215d40d987bd0272045c2b18d650bba18f46e4868909c643ba6b2cd650a9e0bdc7b94dc98b8249bc48385868f7b246448580c5232e54042a4840f0896105c22b80b3000e011c1bf8263036606d40bd82610f7a0b5c58ac35f2c7a0d8a0e5c63b0442072c89e94ca8f7b07843de8e35162a1dec7288dbd29623722728ce691c8e394411094ca9cd339a47f887f7079a0f5c9ab8fee9cd3021c47e8fac9c6b42547fa8df91d06021c3e0877b0fee0f341eb9357211d1f063d787c12932162c0e747bd8f721ef43d7877f029a2c546fc8e83211e1fdc1e69356962b1f0458a8dbd1b9218ec0e54b158f5e1f04a4c858b1fca073c0e580871c8d072e11081ca92330dfc06281f704c1243686d835e921703141bf826303523e02483c56128fd23f631d822111f923fe37b86f306c923f6a65913d039923ee23e813885f30bec17c46fb8df645f247bce691cc122ce71a88b31eaa079c7a248b383e207ac7ea48898406098221dc3412f1d096677e806504b2122c444425991fe3bf448c890d0876241c12c88fb00ca0e441c984590cd2116c05088f312164eac47e9477104e5ccc45948f38aae23ca12ccefd12322434032839107261164334843b120e23fc2ab8259121623ce28592072565096677e8919121a1cac21d890711fe01941c98391115e22cc12c84590cd24eac47e9477104e4814922875311e60cb41a682c511ee0c941c448ff915e3bf421d8907162a242c9d588fd08e254dc47f4b158876241c77e8919121a155c0328393072211643348b1525653cce244975c9e4b005c00e80b312793bf64448065071e3bf491788fe9dfb166c2d4841d0cb93b7644b88a3047222223d0c6b127f513ee1a087a082ef13ec0bb4eb997465bb23a8c02b0ea13aa62f98b608e5f00dc3974e05811a57da6c5c5151e4930fe37f958c865f0ce41974b8581965d8a5b4c1f11df926562aa8b68917712cc45d48b5803a22d21d0c5bf074126260fd916092ff1bccc11496f8c7a5fba4b6c29b2fd9256e0318d8a915f0e4c457493d9f4a0192495c5431709248e01d95b48127024cb2a491d8aca464248cd52700c92426a9480648c475cac31144b98a0212e2474c5372cb9238e324961691bf1434b5948dd823655fa45dc4f1205522d600d936e915f5bfc03248ad8ab64e12455c5092d6d2276286929891170d04a7543a1806e0e82443c1a31a7922062ca85a10dea185443fd7ff0dc520861a492a08fa704442ab83132d711db639d93308eaf3c0c0f58e208eab15a42b383b88e5f16fca01814c81bf0bb406f91208ce70a041428f988ce3159439745938b2619c47ad81851f1919c60c0817d2079164e7e38fa303163ce2291c5930a465d422c9cf9f1e69148e0be81812039127e6f7817f1eed126e2cb97d4888b511c78043a9a1821624713438b879a0f2a096c0a9067a04b216ec72b01e30d543b6406585ba03c4032813702660ea445042dd888a0b74c1a894485bb111416e80f100ca0e2c417896d11e24a044c8438b888a03c4032882f026a03c416e982f0e7201943818ec7071603c403288872f3e22ac18f934887170c9c08b800f00421b4407794732bde25ca16ec2dd088a) (q (ReplayFast.packedGroup 6 0x3d0a9ffc04b0bb24ffaa15c4e709d217ba7facff504363ac2a01d3ab205a5bd47354ff787263fda7edcfdb1cca07b48134ff383ce07cc7f953aba7563fe40f98e58842308447e1820b1f39084610482111ff94d8e7bb936329d240840be8fb4a7c73ddc9b1d3631bdd4ea61c8839308b201929ccc4e72fb148ae9d4815683a318ec0e84ff787224e640324feb9fd62e2c54d834b15f5395e9158e571d0a079c7fb4e5783e6079472b53ab83ce4e760f28e869f37084c7cd53998916116a9c2c03b2b713fae5c58abc9fc3142c2be4f0d83ce3c32782cf051fd60a147f0537fa6aa47d29b4c1e303e239628c9d3691ec13d3e31e86a72325390672081e71e9d4dbebbd8f76a6d33f7c0f58e6aa6cf390c7b081e71ea14d0e8159342a6c3420c791828d1eed4d26074933ca6470444b479322a68f40847f681e71cf54d0e06f854ea663079c71550d58b2a4352994c117060d4c9e0719776a2c716848b151858602461418352cd964a29f41aa8b56a36f46dc9664fd58de61d8a540ca8129592cbe5978fd516354c662b2851923e9407680e81891ee14c562ab953908ea4d0a97bc4750d394ba62f98a94a3f31ce4185470f8ab61cac37486cf23f21c3a96dd205239a4ba2581cb0325d54ace7388f6903d63f8a0edc1dd26f6076c08d854e9d73418c80e836b20d92e8e5d18eb925660d0c1a78ab2a5675b9455152a7a6b60954c038724a543382c8f09220971b14443ff8b11171902de02784510186023405b529ba5360cfc1a08a98a5372f6c19e8ae0a4ff1dec3c28098a4ab16e40c690c0a4a3012c0bf80689a6316546984221830e08843db48fd810e05fc0f588fc8f6f00943db524d8a320eda922c5651121487e28c84fca43b1cac47552118b8e06a43185207832e5282862c5cd040a4312901c50726fd46de39a87390dfe5764b6e85e902ea004c07d9802a3672114af681caa32342247fc821d1f790b7e84482df20a9462e39a8737243a505216fc2df1ff146261a18a9ca1db11d487694cca0935a94824517dad3a19728a1c519228545c61c880651212120c3408460a2c31444b185143a21a1b6438e513da62a15f262ac11118a9444e07189b6a21b17142e191f4a20b413c1c19054a1f3145ca0e50efaaba1d1a86dc6f30a3a551c2e18724a18f2cb41348b32a12b2b041988a9ca11f1454a0e504da66e3ef2824c7bb0ba25d520acc03f02b13eee10f82251f7540ceb4c8662a05712ccbd4502996064cba7fdc1fd10713f56594835314dd058e10a81629f97086c1224fc7a2a2091277ec147096212bc321929a8b1f061477e413d809a04f441d876b0b1e389a7e0c1932fed1f9e0c288191df91f1e41a87828bb7163466141638bb6058a33bc63b1f461a5c2eb87c70fce19da7d2d18b1f47083ca5b4f9f896212b46784f9381d226b27b9c0bf2b8d3d8e0d681589e6b5a940934efd8bb2389a734c03d2d8539762dc81810bb21812728c0410b0538d606884a89bf3170435986309b930854b544d6580a62e123a8c3d90ea12ab635587c18c7a1a2a3adc04900d1160e2a184ad0a6a4ce41d9445789c6573a22ac3db27a506fe283931882cf1724ba5408b8b2a165c3444027818a1154a80857506fe009c937844b02ce0d941af87392e8613bc37c81bf011602cc2a7808d024a1f020dfc37f018a04e41bf816706ca0314013926f06be5d0c27795010b06045c3ad416782ce54042ba8027089606fc2c1837f018a49bc58a848904c2045c556444f895a56620dfc37f018a04e20b3d501004e03141bf816708ae098a0b3c1bf0286059c062802724de5404227931109060dfc6e483631aca48ea6e4c1bf0286059c062802724de5404227931109060dfc7228d6582a2115c1304483802e007405941bfaa02009c22781670906359415381bf05660ad4c154d65818a009c1bf85850271120e01380c52ab60dfca80804f0272120c03c4d45ae860d7a556c54f095a2ab2153c2a5054e60aa669d733104d2ab6a0580c508aa556c0774457891204e2013c37f018a009c09c975d14620dfc06281390ac6161c27f84e32202009ca808575065a351466984570eba153c0858aad134935161bf80c5004e26941bf80c5004e28cc19680a125d621ec8e3969099ef5ecc63e42f798e231d42f98ac4804f0dfca8080c505ee009c09c8cd38ac6590248cc47114c5009e1bf80c5004e04e23e0c27706111b862b49338804f0dfc062950105ee1a04131817b0eba115c457816708aa556c2ba91010ac65d740778587221a138c28d95f72d0e153c08f811726720d7c1d987c1037e4d84370907f20ee3ed48418f230bb21b440138dee8f835df40d297768dfb13dc3af84588b131bf437c958e85ef03141bf836306ca1f0409c91010ac6161c27584e9022e1154aad80ef05ee4434b4382bd05ca049a17bd55b05ee0ba415e85892d0d242e1eb97d291f75f2466947c186fe031409c837f018a5d741b1910106ca0a6c22a955b0f8209841318327034a03bc36f8ef68f830dfc06285630b0e139c271975d220254041b1811706ca0a6c2ba832d05aa0934bcc822f0d5611642a48309061a0db43f587bd8c161a0e98689ac82cf1ad40b341cb921641248264167818a0dfc1308167064e072a22ac013003202ca0e5c37f018a0d7c1b1813908aa138c29a81ca88ab0314a80837f04c6) (ReplayFast.packedGroup 6 0x1574a668c9710ca1bcc298951d0b963a1c2109090976b314409c95b3176a4a744d18331133d4a764d483710fd647b4a9c89a2976b2ed44178bb52a7e4a74199955ea53b2884ae69538976b29245da8a1701e64a7411c89f0ab67269409c8a27105e60e419698412b6630eac20c51d3081294e52984a5212d6106379947927dd60e6c1c8c3b2a7f1bcc28e953eb0735734a664c51b07204d4628583f8c6e4242628d83b307e6104a768c50b0870cd44d154ed868253b2c20d83f134a28cc1a68a12b07b51e48a54a6d8aba29b2633c07f2da637ea628c9a3066a26d255fcabf3082319c64e4affb07a32041998c50957f2b3c57f8335157d61061a0834d187160fe1b19088b07b0d041a68c30b07704dcc1cd7ff0266287453289af306a291ac1bd4cd15c93e9633181e128d617347fc947f010e3e9484d5135a26a3e8abffc3632ffd46762cc919c8c97192c39f5835a99a54bc432582f83c20982b56c1e1167e052cb568f80b0475a74b59581b8e565f12c08c1831e7d601e3358be4a25b078489657cf8b325f3a86bc355183e19d486b512d9c5e5a74896527da0d20df484451cb8dde472c9e0927ca1b30d4c86c5803a2324272c00d05113d95ffe7f59088ada726fc0338a24990f321c336866b1789321eb698c86a20f3914883539f86464e7abf7c25107115fb6ba98dfaafb308cc1bb57d595060cfc548559591da5652be9c99f047226c2b4cd6052d322beabe6cccd04722f7abe4c169037943361b890cd0fda137c5889424a09b426c8268ed6af5b2ee40548c52af5340541408f60af4f08cc4dc578980125e22bc7c35f21115916b228a68af1b0a8427e45058dd6442225ec5050d9e12f295ad2b52aed5e26209933893f308d44fc412d825a02a4badd75b0f4d441e9e18306a19b0dc488390ccaf030cfca2a47d386661f4abbdc55d302149ae1a2926aa6ef0d4c9bb5745abfe28c252cc17f14b15c662a1971891d3152c4745417a752505a3d0c0c90f4105de2788176a4ab00a492a4e05817e38125b4c5b916d122d600888b4925714f4495572b8cfa19e434080650b6149be064926ea86350c4ba2517f82ce45fa87ec59521f93c661ae8f1890b7216cb9544b98aa612e2935c73124d528ae1938a2aae3314dcb8c576b82f65daa474c54311d15d8e2e897cc8da703a43694cd999b2267a5b2cb6515215d6e4078b809df343cc77c575784a640b2b68c5750e025b422c4c6810b125d0a5c0c40d1701332e1c8839319955d464488772ae9f0ccc3d4574d95f255346314623a33e50b431149078de61474a3c8906900b33544028cb2ae130cfc4cf56ff80ca122c9d456f58a321b6430c871caddb142495d568fad1e5ccab12c0f3161d2e062328b808677589419d8337153d4d562b294a726a959feb3f86c90e395bae3409332add33914bc648ef8dea236472288eea51f224439e8e4511b25b42584cb0906e2137c26a928e90f319d443c9484adcb12b4b4e914aac9b11c4b2656b9846a0ddab5bc45b00c951963299464a5b3124496c56b3a292197ab58c39721215aae19f833515295aa637a86f12b1d5a6619f834115352a4e19f8a92a3bf189c16381c296e3189428f91de87330cfc33a839916e25212b47c21b2ae92a4e1b4833b292a2a4ab43d655057959be55a8397156d597623e92e2acab13f48d89788ac8b08e44fe485b828a050c0dc44bd90b612f2b20c5c1033958c611c934cac4b2ac419f8a92a55319b419f92a8a24f02848938c56ac2f27ec4d98a672c8602e452a80a91dad529e32d94a6abff5e9c53355f793f608cc4f246e588da1b92aecc60b097548e69d5902c9faf3adc91c8fd6ab9f413c43855c7a2e20d7c8c54443815211ac2215171872645c28f7d1ef27b543ae00a8145001a050c87581bb04ae01e2aaac5a12aa956d611c823f14dd56c691d9332ab334d6405c558d8c562f52abfc5ff0a8a4fa2aaac5a70d1543be23a86a099cf08e48774cd98dd20cfcb374cd781e65552402d33f15c5188e10381d50c451e7e3cf880497c73364abf8cd70cda2f8a66cccd919cd55fe33a866b17d555f62d285ab0d1555a6379953fa8f25472867c6ef219d54ee0b5918eaa6f15242a58304aa53085c11586a0aa4f1774392518ba31654faa80d02d06fe4222a75d74f26655396890909ca27b155c3988317227952de1899792a96314e42a48434930f261c4c28022a6c74d8c29146e581521b92a56c4db042e111aa04d1c32aed4a9e02d80bc999711840324cc9b03621b2399c6f30ed10b861a681110e660b8263dc3550cda25aa571cae318f6331e09989ac998b04441a494092b250b8618b82e097bb189c9534ae395c62f74665834128ea3314625c31d2f252f76a3a8cc51896331c5ee833d04720c741b987f1ae161fc2625d475198a14346258cbf8176209c9ed4c4ba8ea33142f98cc901e60204625901117ba1a0495c8cbea8eb04d44d65471ae721faca23d1ed14d9510e8e69682a80f081cb4e95eaa6bb024c17c42b585660ad48ab52018e561bbc07b8353240221d443b91ed0fba1d04a03874687434d741d0543f80764572a1cc23520594e462389476a09f37ec7c0818d21313f967f2821f1d913bde0a181491ded2c4e2868b129e8701942ba93909a673d0c8274d2d851a404a68ecd1d1a5a0a146994f439eee0a0c8414e339c66)))) (q (q (ReplayFast.packedGroup 6 0xdc479387e901761e440748c1c8f2303dcbfe91e919a9188e816817b0cd259a412283710f9e1fa441f880d267e1822298c36520221a0447f89091ad235ac5e48c8501523b5c3ce933704ae189c7de902d04123fe417a8b8f03a602f402b805b00d641a427e81bd0e320544b67415397ea05045728a9b159a14c43118af9269e29f411a902d04a641a45468a7d05463ef40a58f8102a644bc6fd81872131188e5838afb065a51522c4d4931dad14c65668a9b119623345fa8141022e35ac1b2946f15561ce412b902d046641345468ff903a607542c4841b089e4f1c5774227883e01340998141827205044d78227160e0d5c8448389058a48241aa83b2844f05044d790c721120e2429882c9044d14c6875834f07672f7c4178bf2849f07ec0844227a75e189428f82271dae556c05c8f73277905064f0813881af0d54904404d8a62107c331824f24ee40b4743813315fe2d4c0a0882f009a1e44063909708460ecc84880d7071e172c163956507620ed42b3851923f61b5c3114791960e40b457f8ed70f22084c106821b1f7a3fe4a9d909a8f2340b457f8bf30ebf0b1c834404d849e40b4298813316a605044178aff083e2fd47438365009a031c84b84232122172c1d980d711fe54721d9cbf117e61a6c239958d21310506be68c7c81cf114487d40d79d6a08e4675404d883e1ce4816813315fe198c74381e11ad23b5c042804d0426413410d80a51f7a3fe484d92d105ea48343af800700d641546fd80d302820094977848722ea159c09183b30f0e3c9c84880d7071a0012026caff065a2fc45ef8bc9175620bc07b8bf3161e41a41b893330a5a04343f487ed0cd21f644068b11009a3ef4149928d1f82099c99393dc809b02140bd804d01ce2f94234933f087e2f54269862b020e1edc84c40e79202241421b8799015a2f543c8979701ce00125a9caf7153608e45664aff96a62cfc64a82371791093e298841f0cc6093c5fa8027083e14c4331824f17ea092c74381e1022e35a46b58ed7010a538c5838aff127a10dc06880cb1bf6012401280970f061e34056918f2136117c11484e709f213dcb2a8fbca31f2c1c04595cd1f7a051415685e9231e43daae6c21f03ee3fe2a71c6630496093ca66c2cb20d151be53e8a9b1ad235ac1b28aab02be3ef4a7195c309d25d0a298c531083d2fd68448bf528de2c1cb4c961ea8df4a54a4a8eb5184a32625faca9b159a5a6419b8b07155514c609c89e1135e14c45fa82c920d12fd68e9902d044e3b5caad8f731bf6431c8448389259a0b140c194dd1f79089e8e990c721120e24162822693c30e1c834422793c208ac113946e93c32a6c4f08bf4a4e7522c7de5169842a3ef23cecc0f179253743ce8b3e9acf5dd484c4bdd88e6291a57fcaff0d1a426c5dacbb50cda601a5daccdf0cde2fd257fccdb19da1a3484d867517e1107e20f8bb517ba158c09a87f51ace5334939916915fe4fac03f8dfb2a9a285403389bc95ff2f746b394cd24e62bfc8b453d781e620bcb2588fa95ff0d8c8448aff06820cf44178bf8a2d3158c3fa813522d24fac6335169826a03cc8b48a30a4e7158c09a87f52bfa0d8c844927309124f5a939c3e1212a268c93989b4a99b359c5ee85630fea04d4349964301723b5c67b93d7299a4fac03f8dfb2a0202a48f38a18aa0327bc03389b8a99b5734b0b53d781723b5c4d489ab1346269c4cf833120d242241b882a30fd23ef44068229267d33de4d289ed015228a25eed7ff027233dc5ee93d71ace5834844954d189a5334816935b16665594163981718861464afa96b118b1533612b80c501962ccc76b8dfb00ce5eb462186812c35512e079974ea7af04e467b8bdd18fa30dc5e495930f4647b4a664bdd97ba5ffa9adcc5120d12f765728abd159a359c54d8bdd04a640b411a8a7d269f5594163981726b62b6c28c934f2a0133de9eb944b1d6a33dcba653d7959a2be455e8ae515360cc41b887eb0e6215749eb56afad5e2d52904ccd1105e33ba875cc1b105e309a75acc7d105e325a628c2a31d6a3ef25eeca9b18a22a325dad83b026e107c5da813317b93ad60c2817d03064264bf68f8097bb45c475a920909464ebc31382c921d62f7428c8637135a424451d8397148d4ebe03f8dfb1476019c4e452098d023bfc863c32d24f93ad63799209275e189428f8eb506fa0e1c84c97f9283e40b47de9055030a431aa80d6b115dd2ed609b8bb4a64727c40548a42976b503ca259773176a309c3988345264654048268bf2aee70d6c8448133069227da5dac82f17695d3e088974ea2d320bc8b4566facde2aeaafecad315660d8c54b834b211157368f397b3142d56ce1679068aa7f269c4d985f913610fde074850707ed512e626882f18c533de8f38cf6a09b0824106820f20994a76321864d012302440ef4d6797465e3a628cc3f289514c65318421af66291a20fc41f084204dca07441f8842314409b8133143a04cc6b38a47105e1574a6688650a62298c379951d28f2172cbb99091083e425a5dacc1b068a49f2210d29d08422ed409a8abd15ee60dc43787f325622a6a94ec421176a314409a929d105e020463186f32a3a17242e59479212254d428f95fd18b14a766268111066603ccbe687a8810354e49d2808088432ed42108135159910865da8c51026a359c63e8c37105e) (q (ReplayFast.packedGroup 6 0x39484c909707b60e6c129825708aa4244899863726ae3e04ae7856700120ad222ac423083f16dca4d439b9bf61adc84b86b521320f6c355909b0d2635a46b58a3508461edc848856722664d5c7c0904f00124f4c0f082b583d6218c7fc40c9809a15e40648e35212d06760f0866281933a1c07280c9213237ec026846319420f6c0ce847508461edc51e90910ace44cc2e591e1024e05042a58b45018a11741259320833b0f6c0128ca501321a543c3909b0f621fe4beb90912266172c7c0932103c24952072c087010a16247fc40c99bf6009402685790b82412c0ce8ff91f7a021c02580e5212e12a425080c9086e3b5c10f80ad0f1e1e148ba81e103d634c49088f8081cb17048258ff9009a039423a8471084628f484891331f0205040f58b4504962e42072cdfb0b8206747de804b20963fe4043813f004a013404c87870f061fe43be826101ca42448998f81028207ac41a80c51dad03966fd838d07ae0e6c3b5839d00d203942dd81411e4e427410084e084c3292423b8a34844f108cbee909082a7054c3c141419bf63e04827817f0b8206747de404d809a04d402681410ac6107c11387f500fe37ec1308455205a0ad443897a70afd115609b825a84c301340a08563083e089c3fa807f1bf6045c130902d056a11541038f352266382c84889c713860e5c4e044558ac61fd403f8dfb056a04dc4dc89bf13361c8419e9088856b35a46b581890306063c7c08fbd20d24264a7e85e30b8e0aa415586330a3a5952130c1e10ac61fd403f8dfb0d261adc35586b50402425c84d90991d0e3e048278454844f158c08b8227205a09847fc8585056a01fc6fd8d691ad64524bd888b721325dd40c789c08b0b158c2e185850e0a02e476b820d137116162e1807f0b0a37ea2e1c36913f10986113902d28d63e0409b8261056a319a130c26100fe37ec0c48585939608e4a80457f826e319a15ac563026e2402130c563022e35a46b5870526ba5f4c844857f06825912113c13704c50506026841f0282158c1308227056a04dc47f83bb0912161c27389d70cca1734a3042b5844e09842b187f5022e35a46b585852f32218c84482b50c8e049ca3095d307a516161138261205a3fe49d58b61209a26744ed93eb105e57da113c227026e23fc244975d0b85089e2b187f5022e35a46b58227056a1d7c9f586572ae242749509118856b590c2bf422786d207842b187f502f635a46b586570ca21c847fc822706ca4fac2e1858509121aa435982b50172426c84c8fbd294a3b5a2e1d1010b85089e58391710e725b0493395f32eba089a390c5630fea35a46b5935d2c8612247439101212e5d743db89ad135223ecbaf8a4a8b871b7cc014261822e093412a87210b861adcbac866522025d742e482608e4309342b187f5022e170c84486b70d561ad4bac8665212e438c84c85cb25360f54848464796c20cf4bea45c3849a158c6b48d6b004e5e6476b8ff90d6e1aac84b85872136139c21c822508be27ca2bfc7392cd505060268137028240b420f804d0ac615fc38280b91dae33dcbe985c3160e55949eb95fe8b87158c38280b91dae33dcbe981171ad235ac3af87390a9e024c4748309065a191caff82b92c3a28122bfc141205a3b7420f804d0ac6045c6b48d6b14a615fc3b287912d4e2694482851d0dee0b1c39087250b861854722854f060a10549db4791960e294c76e8563022e35a46b589e10a3a5d7437b82c70e421c942e186150f223b5ca5f844b2c711e462e181171ad235ac69d854f05f21cf47228ff90d1205147dd88f88ecb2c1c81696452fa64a0483482c72e8915fe5298141205a107c0268563022e35a46b587910f3a1ce42a787650afe27864d28905ae8a0ae4513479194a6107c0268563022e35a46b5875f0e72153c3b282270aff158c2bf4623ad2a2b12130d79d2139050602681370c4604dc13081e105220502311c41f009a188c2b1879d0f22240638288ff817233dc76b479d86ca4224aa18aa3152e0d44569479194a6107c0268563022e35a46b587390a9e1e443b2c7390ec91e462bf95b28c47158c08b8d691ad61d7c39c854f0c461c14474935d0612089c323d3330c5625fc3238019230d188e2b18d691ad6045c3af87390a9e294c31187658eca4c1c22484e90b0d188e529875f06d2158c6b486228ebf0da41b2908906772a4c5d7833a8c47089c2bfd75d11fe4bba113c3692b6506ce43b882524c5050683481b1034a06cc0cc8dfb1f0242647de85b90bb22962026c41f009a089c0a045318a0e15fa0a9c7bf039105060a08bf502a614c4311875f160e1e443ce902d20d231445a38b570aba51c23cec79d20d11ede211983e8f3b094c19682a31f7a1e740138ed704521aac84d479d97be2d843ccc0f32c4d1e4659f906918a25d5c1dd829b20aa5ab47939777050a453c84e46238a622c1c0a98bf502823ad490483b30c46095c8169069065a0a8c7de821506e255d43f4462387663ad4b579439045e41a475a832d05460dbc7de87e901762e247b2969104522fca298c15317ea050434983650e725b04ad990110d0214c4a6682570c4e42643818bf5065a188c5ef8c1b16be3302311d02d17ea0cb431183710fd202ec3c8823316da5ff45ca4791975658b45b04623a05a2fd41b2832d1ad235ac0f08623209a3fe49ae85670246) (ReplayFast.packedGroup 6 0x5de0269091027e0804879413f9d0e37ec012804d2122172c03d83cd1f0205dc8169461031204fc7c090c10b7a427439397770d82446c09385670dc50e7e012838da2ea591c3ad41779d0e37ec2e5838f079a05dc7c08dfb03c207ac3308ff92136190ca49904b23523b5c3499099209e16e42eb976527fa18120bbce8701ca3e0401280970f0e1e0c3d8877d0f7e495484c81771dae465c9288fbc82ef1ad48258ff91f023a1cbb2919902f605fc84d8fbd20d245542ee81452fee4e0c45d413f8f6644a43bf80970277000c034404d82ee04ec01d822700f605dc1e6813b0b863a1c816864707f642642db846300620e3402685790d9a3fe409f8087056a15543898ed701860fe484d8697041e18ec2eb8fa30cee1f0c41f87f9106e18041cf86ed0d964f42389c087006245d43c387830ee21efc2c78fa31f7a115484d46cd80765cea323d02d1d0e425c32381e1247253cca3590990d760e6c5c780851dad191e21180310566027c2c585b70f0642643df8efb07ce3fe22e1c13b02ee16262e681a78402069a253c085073504ee0bb8e87006201ec1e6804d0af23e042df813b205a5184159909707f642645b4818b0f661ed4894882322ea52d476b909b01860fe635493fa856700c4211936d013d04ee7438f8101ca04ec0f081eb1ff2190c8d490990736425c35b95fa82773a1c03d817701ca3e042df83cd009a15e415a8423212e033c35b83e907f60fe425390992bf63fe42c4909b0bae04ec6b48d6b009e0acc0bd818120d23ef48a98171055246c2159c63b1ad235ac0a687ad10761efc88b81cd1f7a088c0cd915329ba422415991b08277426c31d85bf02763a1c018838d1dae11848cc85370a961f0c09387f9106e038c1cf86cd10a116263d094c71dae3ef40c088350f5a053215ac03122460e720bbc39500f60f347438dfb02ee40b415a8647247251ac34985890b86100a323ce8700f60f340bb902d1bf60ad401886470e2642640c785b70e421e1c8ba80971dae000c04380691ff21e040fd8b8f104652d484d4721831e20fc3be94b500d21d6c84d804b1dae48f47de47139d0e01ec0bb902d079a37ec15a864700621acc7d24647879a00c41ca90970806108c04f87870f061fe43df839d0b160f9c7fc946b0b8718a4a3343e7810e330c0e68fbd041a178c0cb91531dad0ad6743902d00623e04a308189029a52443d980030f1105de03d8177056a1adcaee42b584020e54829840282ef37ec743803100f60f347c085bf01ca032484b86b7033a0394026857902ee426492a87ad0f661efc89491751dae1e84a49909b1ff2009c31d9089044607320bbc0e51ad235ac04b87870f6252640bd817f1f7a41a48cd85e302ee1c4c1f340c98846526a03dce87019240b415a807b212244cc01e946d1f02518484c802f16d21ecc89491750e423b5c84b844b81864c2203dc2b5019240b474385c3089600ec03d822783c256e203dc03b0d26089c84b86b30d52426484d86470f0644a43df87d10ebe3b5c0278765018601ea3b2c17b032a45a4122475f8b9a466410d8ff9048a07ec0bd81568c8f175c01d803122ea3b5c02780c300f605ec0ca8fbd042a025c8a38244844f00c411387210f0e1e0c3fc87bf0c8e42642db83d50739191e3538efb2136128e7fc80871f45112e2e186931d0e00c415a80c9205a01342bc8d691ad63e04a3085bf0c661ecc3da87af2252208c3e691750e423b5c84b80c30d661aa425190992136112c0c594b5013e091467d839704323fe44d6910b2112159c17c46339f0205345b4817b02fa42648348fbd0b8253a42f18633053a1c5c91f45c39d0e0ad4064902d009a15e4323946b1ff24eac3af85c3212d1d7e04380310e420e6c3c190990f7e11447d1909a8c8f3a1c018902d009a15e47c094610c8e1ecc89491751dae1c84a3e90968e43089c04f4647829a2da40bd817d21323ef42e092488b8703342544455832a5312228c5dd035e200215ac2b508aa425c6fd80c9205a3a1c22886930b131acc35490990afe426a228ce87019240b46fd8455212e00940268579094210dc2c4946b1ff24eac04380970f061efc3c68fa32136114476b8049041a02b22c4c3951d0e37ec012902d1f0251840c485bf21821ecc894877f012e000c04380691ff25dd432197b1213116167438025205a3e04a3081890b7e50f404f445588aa3a1c6fd80c9009a04cc2c28589056b424489986370b964d5c2b391e10016049c08b8f27056a3e022c4c693205a0f5c2118c6b15aa17cc9dd8ca7182e162484c818f0bea5f5a2c4c95912ae1a9c3139785168632a49ad834121111616099902d1d0e35a46b58585212244cc31b85cb0ace4784b078127022e4a7410386628b0b0f5c2118c6b17a208e46524455819240b47438dfb009a15e46b48d6b08aa425c25486b30d521a4c84c909b031e33ec7fc857f212218dc2e5856723c2583c0938117253915fe0c78cfb1ff2190c1ec85b7296a20f442087af0efe2da4bb28f811dae07ec8c644559d0e35a46b5890b212244cc31b85cb28c2159c8f0980d2816583c94e8206856b0a34a72977684c3098423a956c81933a1c06482b50d6a1adc0729099212e5f74848839b87aa115215ac0c91d0e01342bc839b212e089c15a439b819e12a215ac0cb04c103267438d691ad637ec06486b50d6e))) (q (ReplayFast.packedGroup 6 0x33c12f4177a132013420e8dfb209e04f41ed9775085e425a09fc09d1f0205dca27409d9f02013420e81a3213216e404e8ff9027e3ef40c08e87034f02b49f6948e827f02dc6fd909b0c76013c026841d033641a474380e5015a1e0c3df9199039a3b5c111813f29b902de026841d24aa02dc3d9409d9f02068c0738f81213216e4027804d083a042474380110012020c017809d0f0e1ec4860904f170a41a20d1cf812136013c026841d02ee3fe431d81a32f5e3a1c07297ab0159068e027909b009a10748cb8ed723321f1405bd129016d05de02786b51f02039c321922c81cf426c027804d083a07840fb86591d0e3fe4072863b015a1e1c3c187b10f7e07348cc97af04463b5c8449197213216e492a948f1bf605ec060917b20d102de74380ad805e45e2055c56910c5013e055804f0076173405681e10b0902b681680b7212e039c84c869b009e02b4055804d083a3a1c0bb8ff9049e021c04d878322521efc3e881c9048a05ec0c28fbd20d2014ca778fc1053a0b7a0bbc5cd007607ec5c781571dae065493940e788a2013ea308f81205a013c84c804d083a069a027cf81015a013c0f0896e809f40b402680ab015a039c7de817d083a013c7fc8e87005e027c3c387830f621efc860858b1985013e05680ab205a013420e8e87005e027c3c387b10ee2013c76b80e71f7a05f41d440e78bba221a027c1471ad235ac02794a303463d3c7de873902fa0534848838f007a04648af40ad815602b40f0938528c102b6816909b009a10740568ff91d0e021c0738fa2815b02b436680aa81cf128c3e240ada05a013420e8f8107ce3e0405b9097205a426c34c80e71dae02b467a8fbc81cf02dc84b902d21361a64026841d01ce3ef40be82151d0e00bc7e3809e81cf068c05540b7815640b4026841d085e4244743803101ce00ec2e680b703c24eaca798157213206547de817721362e3c76b8085056a163a0bbc0ab01ce173401d80b703c2055c0ca8fbd02f60134743842f212200c420e81771dae02141f7d4b3056b206404c4177816e07841f7902c816f039c055803b009a3a1c2179091006240b420e858d213605dc84c85b7016e3fe4043809d056a1e1c1e6877108aa3ef42c7844b1dad02de05580e70b1a426c0bb90990b9a00ec0268e87085e4244018902d03f602dc0ab8ed7032a45d43f38fbc8b1b039c2e680ab00760134743842f212200c4816841d0afe3fe40fd858582ae06ac834457f810e44d404e40e7809a51847c08e87085e4244018902d083a15fc07390988aff0134a308e87085e424401880ab205a10741fd86330f6644a48ba809d1dae021c7028ff88347068c51c44a3a252026a228d753015505de1fd817687cf42640d3ce87005e039e4398b68815b3494055d02d009a10746fd84510156078405690971d0e4eac32180e72132063c1ed813d231a3b5a09ec025010a49fcbb240e79bf640b422880ab03c24eac0738fbd0b8601347438025083a37243dc87850132020c08440e78c8617340cb922a815b0784026841d085e424474393ab0056190c073909b0d522e3c76b8049010a02643c387830ff21e34b9f9099094617747de8213015a10dc34540e78c860134743842f2122069c84c86b3245902ae2288dfb205a013420e80ab212e3a1c012809f0f0e1e0c3be87bf01ce04f484c818f07b61fdc1cf804b1dae41a47de8193294104f60268451205a37ec0558e87004a107404f87870ee21e0c3df80e7027a3fe41f3858d09463ef4025818304120592251c6a70bba18f4903819722da0586874868a827b0134228902d1bf602ac7438025083a027c3c187bf01ce1a9c4c440e79d0e40b484d84a32136425c0fd97351dae034cb30843913b902ae026841d085e4244743802b013e1e1c3c191290ee21fe43df87d12e7e42640738fbd0096060c6e4909b01563fe41f382090b1a0592073ce87085e424420e85e3032e37e41e6839d0b160f9ca338ff881571e3401286ad0bba039c76b8049010a15fc7de81830426058409e8241015603d40868339161d15fe2ee85c7241a065c874863088a337ec816804d083a3e0401481891d0e51842c29091013e10cc217842d0f0e44a484b87b10fa22da4a4c90990b7a42742bf84510b8725bc84d44518d3233ec2288ff88aff10bc84b842d08660e3c81694611f02062493b820708a2426c2ee94a70d825ddc8b5871720d111466b48d6b0d323f2c1228ed70432442c17c908887f300a4a69925487df5cd49d541a78d2e15fa0bbc6ad08a104fe151908880f70aac27e404d9d0e01ec1e6804d2122172c09f83ef007a51b484b909902ee5cec7fc8087034e40b434d83f924724efc84d824f048a1f3c3e5883f0f7e07342c5858d0c09093e10682091dae3ef40ca94a082ef013484885cb1d0e3e040bb81e103d63fe4321866482ef0134848813f28da42642dc8e87005e01ec1f790971cd2159c01e85cb071e0f346b58177205a062c34d8b6927a61ecc3da909b2252208c31e9175012e39743028ed70106021c7de85d5009e24ac7fc81450d1e43c492541778b723a1c01780e5012e1e1c3d890c1030241a46b28fbc827f0134848813f008605dc816973b275637ec09f804d2122010c1fc8e8700f600941e6824f0f0e1df43fb915d009641a40c98fbc87f305ec8ae424f812e020c043824f1ff1) (q (ReplayFast.packedGroup 6 0x1f143f789ad2cea2884aa689b28f8b2c1c44586df0d474464351470f903a2d4c18689ad0f8a1ff48f3870f14451ff63fe8a6a8f8b1f144d9481d861a222c4d680e9261a606c40e8a6b136a1ddc9f84b578dca4c0c9bc4b5388520484aea92209117158421481210e76423a34fc6930d3d1fbe2b0842902421cd484744298ae6440428a811f0242113c21495228d470b3c8414525980a222a21fc3730fd21fbc4068849087e1a8c29285f12cfd2d36a2884e721fe11f48808561081e4384aad933894a7294c5094b47a9b652bc04f4b438ae62d0a5a2cd0903d634a25a1c48d2d012a4e1a096aa94b31ca41854a53934a60d45134a39a74a564a47ecded20fa39dc7f48f7111fa3ec24fcc55b0da5278609889ec93b7321cc144919923228ca4ebc55d24012466395891892df5e945184959aac226b2445c88b29923052411d79f14610d361a6882292af12b4c114919af8a26b2445c88b12311f3e8f687ce92332d34551490b970e1fb486849058dd64742480d6a1237e4ae23d4c23d2d761ea4294962091ff03cc474c2390aba0cf4673852f0f51238e1988a9e918f0d04c21480b9016109245bd54d2df1221eb2b91bd2b4920fe4da954d14451d3eaa68a1e8d3f0c9c395830d10fe267411e883f13560ddcbbd866b0fd21fb43f789a9240a2c4442490e10e9e59cc34f89a709be13541ed8106907f0c9c08b85630ae60c34c1883770fd647b4ad296630d92221c23e840f024210d4910838f118e20fa443d65115c521fe1a08873a8e214a4b1248639442479c4d9432b83c20caa41fc40f086a467496190330b965ba431e883d89da4b8a41bc5132b3520d6395830d2f89208e1a58a969003598c119955c8ffb1cacc1889ac8ff31cac374963524ad06ce37481b325d51fde47d882f13691f3e2ad96288f9728c451986e913da26940d997008f8b1c3c4da47b98f7236723e1c225045236e23dccd93030236423dbd50b17991ed65648ad30cea2a5a3d0c067147d1e761ed83d920e51e461ec90ae83a301240e842abab860aac15496548f1f00a40c683db29e2495238ac5552c9916262c487148f1b18f48d147818b2a1e0203dc2a900f51e2651f891914951e062cf866488cb1194238846718d91dae31995b08ecb139c27b94788ebf02141fc47218aee1d7415a4715a12637d41ec908a8e2700ec8ad46fd83ce39fa376c5692bf11b361c883932d6d1b2e321814724ce5d0c88546ada926332c321814724ce5d0caa2467780224e8a2c1c3f5007a18c42c1945d21f9191e7128e7d096e3a1222cc4590dfa0f149be446598e21194642419ba4ce066a31dc00d003e03ba319c5c91e35068e01c81a28c0b065c2e385bd8b7a53f204cc0991fad020e0418f571bae063481345bd8bc62d6402f85bc83bb07840ee45f587b217d4b9f405180a20152121c2130486163a106c20d2ff5180e02587f68c03146428f91308b872f0c0af8c088b7b01748d0458d9f5a379c0bf8f6a8b13162484683db1be516261ea83d71bed16167f28fac89470a6c1b0447b8bb216e43019269291d11862568519059a1c92228d01129d5112e2dc818d2a0e495221cc17f1f71107e256921e87df192498f43e78e2a13f21dac6d723710246049935d01210ea645a95e303bd0e6e440871e857b303c9e38c8c856b0be4471425fa78e2802127c08d017908361068eb104123a9a106c20d1f35091622786de837706ec2f495d681cf0b1c987409f91da0af204dc08501cd000604d8001013d088e37b82ca828302d40a09158841f13bc2a2876083931ce439b923b282a05ac1af41a38e1601da0cdc5ef26f906269e389ac82ef28e4a7e817506ae017c326846082c31c7c99986f30e6a21fa0a0c057016904fe3df9116813b372410a824281333fd4107820d1da9020e0418daf031e3df2041c18b031237da027c215295501361e683b4806f013c04c803704021aac2e69166806f0264027804d083a3e0404e817b027e37eca638fbd030242648b683cd07f60fd484b9091010600dc2df839d1ff21ff43c58e87015b07ac056413f9f0218f4355806302fe413c0a08fbd0bba465c0b0409d9f020264027804d083a02746fd813f212e020c7fc8e87005e07ac05687870f6243040a685b9212242640da83f522d9020e04c804f009a35a46b581f7021202dc7438083086625bc848839b213104fe04c804f009a10746b48d6b085e10c48488e87016e3fe40f580e5815a4fb40a640b78c7a1aac0fb883903b61ce4045865e813b3e0404c804f0d56013420e8063013a3ef402580e51ff23a1c0f580ad016e1e1c84c877d0b8217743fb83cd2f6e41a2072c099009e07dca498ed71d0e25bc0bb40cfa7da526204ec0630132013c02685e9155a103c04e949702ea0664834409d809e02642f48aad0d56013491e847b1d0e3b5cb2081768133013c026841d213602642c48dfb013a42640678fbd030e3a1c072802501ce3b5ca4997af056a532a073c02507dd033e04e9099009e02642c48201009a10740c8911f1d0e4244bba80e5083d0276027981d0133013c7c0809d01323b5ca49944e81333e0409f9099019e3ef40c0909b009e013420e94b30f721e1474380e5005e0262067cf81013a513c09f809d1f02039c84d804f29263b5c9bd8e8702ee066c69e85ed08c2033c84b84390296032c4e240cf8d6e) (ReplayFast.packedGroup 6 0x57c5979253139d057e0af8292918b143408b947301c62312149c9b5146a267a0afc5572cb65c0c91888270fb227f40af834f052609f493e4a5d93d20d544d04a538df20b4251cc6e924c528d6c02835127824cba4f9cd392a2923be00e80110012006447746f9826e1be24f3c9a1105e281237cc2c305921be44f389f315f22abc580850d305a2a724f9c1330592298c09982c305925a224f3c2c30df2279c51a82c30df2279c28589f293cf17cc9e7882f13cd28d657d95a7155527ce36893b327b6471455849e78a26498c429885d240a46b44ed95bd2e022eaa4edc11706463344ac094728df30b0c8ec82c906460d64b5389db22e2462c9b88567260e166486186f893b71ce41ac82c323b20b2419189e713e62be45578afd01ea14349b881170ace276c573943310562c44504d229281527ce4f3940f23b20b0c39c811706460d649b889db2766283455386d11e761b9cac349e78592279c4f9813314c527ce16491d90ace5c0c07186f92b0d279e39c83590586476419185f301e6144c4179371022e099c4ed8bdf18362786375969b069e45924edc231182125d629795172a5204a24acc3c9078e1a2a48cc277039523beb538a5c918f143407992bd2461222e28680f32e4248c2440c0a124e9041608289b290d70e8c91986f10dae529a433c50d08a1218e19197ee909f1b24b668722907f0944ac84835ad922b0237cc4e90df25072411c1d32309208636491b8846312b4922422d846208b21a1c34324f920762348a0888f71a4c4ed4243830211ea04ec183013906160c2824281930f5c064439b8c2a0e6a2bfc1e70afd093e02b824e81f703ecb5e46f18a3e4b621dac6f10769205e2cf9354901715d494744ef89de23ba401c31d28e11cf60c393fe86071cf418147fd86b646da3f7c1672fb51f169d68e408abf157c84747c391024d423dcc0a916ad1e7e2358c7889f70d0427d476f8a26581a3a7c5f318d11c3e56985f3193d1a8e0b993628d3f464c9b493668cc717a435d457190ca4b6c436434d866a0d3227dc7e909f602ec90285290a4e54b22adc33d16b5156619e963088c31404a6b44518aae47ba12fc55704bd1126a22845087bf146438e4235822208d2174c5692ea1097e52f9410846b0d24ab5414182222084ac94105944247cc507400d826e0414224851d05d20034ab4412d83621c92006c56305d21124090851d026a1bcc08285732c861fd4032812d046a12b48a19523244256dc6c591330dae001c004800d001658fc0a090df244a156c67b96d31b22363c1408d96846b26944d680f304bd04b6174964300ca158c3fa84490242147409a86f3020a15cc1868559095a450ca9192212b6e362c1ca91330dae001c004800d0016488cb95963f0282462c3929011244a0cb42ad82cb08c249642b886630d3e04b44f98a19046a2712096c0f307be019ca80812d13791a7e50a89c113de08d608882352df9198e4e19323146a019c3dc4571934e266c4cf80671b861f0c3dc4559826a158c3fa8959134e26b4979869f00ce4fac4cd4449889204d42ac44498ac60ba40828573095a440428a811f0242565c2d085a70df21cd43b0854f08925c64004954125c915661748105061a15c4331979d192231fc2ac930d278e205c609886b160e1d243988c3a8cc715c436f82e9061a218c58386a28ae359d44d644ab8e6228e43a4412d822204b221fc84f06ed0ba609b813505d1097e12f870f252d0f7e288879f07bd0ba621f8105061a0ba42558a53146512ae41f88c70ae229b2174c2e9020a0c9c33142e985d20484bae8463061a122425589b514ae1574079840d23d226b4910951b0d920e54405874289570ba4bae84890ac61fd4090830d0956269448c8a2514521574910951b0a221b241ca91bb10ca21b492e880314020f7c387d3eb2da512ae1748121061a12ac19388c70aba606c4d692210d9246ec2b8d76110dd12ae28e981b135a4884364855d237647c443787f30956605c43f89a089570ddc255899d0476266a2add133302e189c12681bd01fa52343889156897b06046e2443f820a10fc571855b097a29322adc105144d12f6090810524421b2418689a909570d04b9c96250fd614a479e443f820a20d4ab08ae885d304d4186810505d2292c535855d026e26cca388a3085d304dc0828579061a04d4bd293d70a2626a417489b488531ba443342e98aba1fe2082c135026e0ba408289a501e64384512975d08fa28a48f58a2f08522784509442985d210fc583873904be10a44d6443f820a47ac17483270ac2147408f8573061a255c48c410585d228c40828b4d145226940798a1321c2289421f89e1145d10fe4d281110ae21cc48708a250a2215842499101135a12ac2ad86cf2c6653d43d1860b271e1dba082c2e914624384512830d1116208c36f89ad0ab603a425e8a33160e280416780f50dd6357408242e98e1e0ba4bae847d23d61f1421f80f30e9e553450c890113d510fe379851d2eba11f423191eb21c20c344d389a313560ef44d897d3133e0cc4337843e8f8b2c1c39c8429135a558434fd3c713410ba6387975d08fa47ac18682e90d3e553443f8a228d3f26d44d189b11356231c8fb897485d347ac09083270d3e03cc8f489ad08523be491082e905de1b248e4834114d2221c4f3469f936a1a7c4d8470f8e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4402a81050de6474c0c491b90d9209a428695a113fd09a602a81050312474c1da82750a1a015419493db10562c4407a906921a6040a0c4c10523a6062428693db104e20a405d860b261a2ea4554959317fd04161348a6304d2283c134810505a20ca4161927d144231548c442d18a1a4f249ed882b1622159c50442698646282c19182d104d22bec1a981b284d30c8c16893cf06b249ac1344359905e144cb4d95bd10ba46b44ed43238a160b449d985f3103e2ac2168c32314160c8c4d78323065201541ac82512b0a0b421acc32301ea144c168882f022e4dc41ac826710c227845ef4323a76617cc4d04173a9ea2872082c17324060414a02920302e604149e7832313f22bba191d3cf24c659d441283b32192338a082c3230aae4aec414860b07ee1ef408243f78aae4aec414860b111a5e8c57383f715e5223695d88290c164c3467492bf18411ef6af1881b01c65e8c9f38af2864717ccb6493b315510b0e18b8a2082e705cc194805505a2041436f85f32f465b248338317157505ce08b937106460d6443092030f7a0b0c07a817301ea1b4437589b701d25dc23dec34325761ef44144861ae3e1ce42b495e311222dca411c5a10c2a1bd4a1a47898c2a5cba3b7d0d31e451c56a9b84348237046c138ce450232008c1828271220d186e36a850286a3282c4d791f314390d1e1a3899f06a22972214ca11136a0d3c4fe442180aa4e7a191c32300aa3bc21a9c42106a20d4c54d4421ab562bea1a3c35314b90d1619183590e7223ba1a1c5550aa62b8a164c0e916250b165788a48858743ac55540d7884226ba02ac13305860b2416280550652035c1a28a7114e629bc18b8342868b26f418b91f324fa0d2458d42c380aa0d143b782c301ae04dc32c8881154e29fc9f98a7284d3319460091b518c5015609980548147155c463405586fa028c16280d700aa268c4d0831704d244141a3941f136901560518137058a1dbc06b80552a2210a202ac37d026e0b14128832901ae1bcc32c8fd50a8a01544468aae80ab015450e44298852299450e82e1141510a6bdd8a23301e27fa02ac17b142e27fc38a93c7142a26b4312851f2762393c02a40a3826e028c3b7861b0cb210a44d98a630aae484c5354429826e1e249f984288f1317cc4308a648c37028c3b7878913661dbc05187890cb204dc1288a4b114e157430d89fa8f13196409b878927e626ba3c4c5f30841186e4528a4b14c6215c3c484670c362952214cae515f6144c2ae842885a3208c53140a38ede04dc06b8a1d02f60b4406b89cd2dba19a43408659144214349ed882b104a17cc55b8ab90146498a4e6c50d27b620ac4128a211472288a3b7c76f06fa04cc09b82c50652035c4e687a113fd27363d089cd143a268cb2d8a22939b3f5450e87290a1a4f6cb9289a28f430c5c01b43b3876603cc555476f826e1dbc52f82c30f4204cc4e647a18ede035c09989f31442299c18b8a63136614342ab88c72b4243b43d086c92466292a4f9c9ad01d23d1c4f9476f826604dc5748a5f01ae2c044d780d716022984368882f01e60b0c4e48a4726d621748d694250ede038c9458a3a960317cc57ed3f313452ba606b8ae91e8e26b2574cae9157620d455e4ae9943a3e4cb814a5f82660d124f9c9f318c50d161a28a5f141d2abe18b927c94bf0d144d980d7068a47cc5104345826604dc06b832914be144c36889ff062e56841a24a5f826e4ecc06b882294a750cc4d449f3ae062b021a2d27d068a2aac1a48baa868b0d14ad14859a8a6415a411ca1d135e1f7c50547e18a9614ec21a47dba6d64dd4676429780824d5a0b8c29702e25de4c0846f993ee26bc50591cb14c1035e09b80d68ddf384470384b71b4d0a5e0b88db702fa37120b8cde32ef23d820afd267260d046e08d80191045035e099815f0df205c42a8856701ae0d641ab87e10dde03cc1d989f32cf603cc3ed885881af05c42b3855102be1be4191927904ce035c8e982c5052e1f8659693c716a10a5e14b86ef95362bec5558aef300a1f84986429781e60ecc4f986ef06a60a5c3edc7bd0fb527ce67186d526010ece8f48c1c81af05c42b3815f0df2035c53e956116a1035e0af89af14a62c1c0af81710ad20c8c93c829d07660e1c06b976a82e747a4670417186fa057c4d78171160e0b140af89f714ca0d540d98a6282e3057c37c89c90df20b448e9838702be26bca0589f302e634e4a7e817121ea01742ca86f5000e1c2c20f915b19e527ce53289f706aa5daa03bc17302e216848bb405593e620c45a797e500aa01da440d6af14f91b4ea059731007e081a0afc15f1102297c09986d2903f4f6c8e18a388da70b144d98323058a2abc2ab850d06460d5cb5386f906d226d44cf888513521cac37486d10da6207cb3c8f3b135a19a433a846308e22bc425689ab134e09442ba83bf21ce4d149d885172ede54dc476978c955f143446284df27b620ac4129263136522060af82c50df2297c0998881154f17cc4e648818aae48c441380bb118e03cc2f98a6b0f4227ec395835501e231ec4b5969114aa22045334a5f960e057a51ad5631139057e52991d302be04cc37c89a10aae231c4dd850d27b6209c05d806713d22844501835518f65c6c4b59691141a281c440c6691101057e099815e8527576c43a415f94a6474c37c850d0646) (ReplayFast.packedGroup 6 0x6cc28681330776218c42f84d90ede159c18e85570e5611443fc86c92f8e2a3a431c133077606cc430c4fb2e71217e09983bb10be0d0407188df0365217e0d9813307760c749429792909f2c4441593da904314342ab87f889b313641dd8f7503651ef62808553257620ac588853089b312d41b489de887b48dc0d9c1b3302a1ef421e81b3026a279221ec1b3026a06cc26c884f087a278c427882109b110f628e8563001a04d43fa885f302e01fc956843c90bf274c3958563001a436492e810b0f2a049c071979713b1213e43081b289b306cc26c98188f7b1ef40d944d989b20eec0d9800d10be1dbc4319707109d218eab08f47150d217e0d98135095a213c4ce84d9077655344ea484f8366213cbae84630de604d42b18573022e1ce4977854f0816217c430c1351339217e0799519260a2772427c1b3026a1ef44f244d9826e06ce0d9938686e70c741b984d90fd106ce546954d16f20da40d9884f173e2c1c5b6484f951a03cc1dd8339108f0c743fecb0f0a52588a0d9c72b151a0eec1a081b330622e743fe876e907f0c4ca25483797121e549f847fd8ffa0c749c348359eda0a24837482188762d823fec51901e64d7c1dd8341161e0dc4294852f0fd62c248f680e30fbb4494364920a8fb7555caf788770d922c44b7892208f7b04d44ce98150af25bcc5b0476f8ede51d45cb476f8ede2a2a3d0c0e311391dbe3b78cc707751dbe28693db10661fcc3b7973917311dbe4ef876f16d61dde2ab833901ee0c74b11476f960e2ddc2b6c3332f750ef61de846b0a1203cc2b694768df33aa45b146f1986e5824566466b828e4f0a2b8ce0d02fe3f32293cd371af2063467f44dfaed2411485e869b2171120e56385f318fd10a62cf96d108351086a818d368813079470f84b71ca50fde0f981ed1e0612dc7ec43b383ea07b47a84389819a02fc366941286b743cc9bf435980ce231a1abc5570e5615c43a04353abb21e8a1a8d70f17790d1e9b18d3927c50d16234881d0cd6211c34e43298dae1db2191cc7b2d690b761d186f085a3002c01080db013d0b161c7922f00c901560998054858711dcb70426184c228ec5ee8a6085331bd4a9342699bca09ec6d642518ede41a2124c483199505ce1a3842882bb05440a79144820b149c86c40d7a97e120cacc4055826e035c082817302ba015419497ef06ae1e8455e40d780aa0414194815d02e6035cbf783570dee155c28692bb1052182c4d1930d2b4220844d6415d82e626bc0ae80d702e609242868557020a1bdc02a89b1133e26a44da8a5308ea1cac3368829105a182c8f688490e82213c28c8682849305740b989b1136a267c336850d0aae0ca495d8827240a4bf497f84df118a268a06bc17301ae26ca112c357265105de9d8959482e705cc0bb8a1d02ba299408280d714c61bdc02a8225148e1574a978865143a0b444109214844b05cc4fb815d14ca05dc50e931d20a21964530417782e6057408280d714c601541ab886314c2045c53289f720a20d5443a887b0c16471c98689ad0ace14640bb8d5b2dc905de28c8567095a29944fb8355022e03cc450889f2bc6247407682dd2d22103c40580a111da074c04a417382e605741248557246220a43058827240a02ec08286f706520154ac5872b242627ac986921b2e360d544d68a1f14325a443a9851904a25fbc11282290cd2086cc0b98090e4a3f7c0bb8faa8493155c91888290c164c344d685672dde5c0a0b9c15d01ae29ac2ab979524610576082832900aa0d6c1c482490ff9035e0b9815d01ad05ce28593db105620942f982c302ba035c2ab85f30a164f6c41491ed02e649ec4d141738a164f6c414860b0be60ca408282690aee05741b481170e72599c3348173089e102c28593db105a212441488090aae1c0c16289a908ea4bdc368957b084a2d74a9f4173935220dc4d6415d82ba26bc191829902ba0ca45c581730f5621f49758aaf18c90c8e0ae89af0cb20c8a16eca6513ee0b7452843238a26578c071810506ae0a640ae80550842092494c90710eee4b3442f86d10fb50a660828323053201541ad9783065209a40ae870306a228743818a61147617e43688317068a4d4c8314351a466580425686ff0aee15a4919928b2b520474209854f0e6a5082191c15d064659d45774345862e419a191c10502ba2c1c50e89ad0e620c8c3d1959313ed0c8e367953082bb057428593db105620942f982c285c32c4441292fa858728e44da415d8be604140ae8afd053312b4194826906b615dc02a811726e21ce41a28fd12bc6599c47881d501da0ba42ca914482bb05742ab95e301c65702134c055107d05769f985f30e0620d455d4105826e05740828a0a837f1b5407481be820b05741948055020a09a450682512fde143419685572576209c902872b0ea602ec4d089e92d22086c81042698aae143495d8827240a1cac4d0921b13d104160ae8105142105760ae8269020a2994395805504a226bc4fb88eb2042084c9bb415d84d205741618269020a29920aec10504d20d4c532841d01ea01544d789f714c21be417090511392287443b887b0492578c58887dd238e038c08180ff05325a44288813d02ba1022168c9ad115a2872161c9af13ae291a134c2690a1a0d1c9294269820a26d4082850d2cb64f6c2148189aa2e5c92082c10523a6)) (q (ReplayFast.packedGroup 6 0xe442d186892cb902ce257801d13ea02ca124c59b083a16a432e8249083a16b4040859b0db60e3c2d490b50cca0154a904249893200760408065072611fc16284b9003a25444a0893b0d9e265449b824910865fc43348502849312e4257401d803a0962010c08112e217cc461401d8492136425c82c5003a2b8c367850b00ca4f6c2a888271052244c90291ed11265a2c4b9966d1241007612482c509b2142c2ab808100ca0e4c3b793a92fe2118c2be8827240a224c00e979b058a155c28593a908c615f44158825105247b4b1b95770042265449396671229008648f966712210076162800f0042007400b89871d8226544b44893867e4baa3b7c24909b20b1403286690d0217cc28186cf1191140e25c82c5010216b42cd86db00ca0e3c85a8503217623cc242951e8a070e3c04085ad0b361b6c85a84231d3109262d485a304921a2433484b9058a13642f988d10472142c9ed8833105a1fcc42492b12e9243bc4908b071225092666593a9018e092226cc4b90b52166c32e82c50102260c28084b912e201941c993db104e481426c97f112ce5e6c4ca44d981020194334868113321cac19f8752897312e412c847f00ca0e3c917865903661364119889689b312e4040979b09b112e62d4859b0cbe0b14040847f00ca0e3c0078393245e15a43b7933908c62234281898312a212e443688148a0716b4040859b0db6168c316847f217e0b142ab850b0afa20a430591ed112625244c089632d16140cb77892e912717e444c42c5858a228226cc0810b5a166c36d84d9208d0b1616280d6911b0204bcd447f80aa11fc442c5a90b36197a23fc13300aa166c2d4866500ca11fc457484f865a1d8c37f8ba281af020458c898c816701942d683910b36597406b90fe810302040598531858a12be2d4859b0cb902ce0328f330a6212bc059808104b23fdc05082c5109e251445f893b06aa1574238940d2d21213e04082c50b52166c2c0c0550cc914c60598081121216a42cd895500aa0b1433244af81020964b7f8669121225ec4b088c112d20d54b8640b3810224244bd80b312c2230425789688167020412c8ff701425bfc334851101660cfc29888cd2d221eac43e97148a63020412c833f2dfe19a425782c51186157495d8827240a5c52059c08104b23fdc05089091322235c162833d2d2225cc05d855d08e25b6a040c0b30102019479988a0816715e40598138895f14341a0970b2a2e21ec3a986692752332c23180a119a61602040c5310ac63c9403286f32eba12bc977851d28a202cc44b88851136020444946f987aa3802341c833063a4a22298c8a311421434341876f113614c4a1989ad105247b437c4531a19620ac588853111091dbe032838f072615a49e246839142228c44c88ab1052182c8f686830df302cc44b838f2a6a1b2440a44d98d6e1aac9d440b380aa01942d48391003a166c00b86650cbe5b6405984d88d9b0c7401b455b9ea63d7c1428ef489b3019449e847f0d990f3e1e78a95177e0d045d843cf8ab60cf4a7043bb87760f3c26c855b95860cfc55944d98be60cf41aa8c9e879f4ba45de43bb869a1c3c12fc33311c506ce0d9825f109e0eec5be85f3150d0eee0d9850d27b6209c05d825f27e62a3cac986f884bf213c2ad83bb03660f3c2ab84d90a1a4f6c414860b23da4c343b7851904be2dfc90a88718d92593a12fc3cf03664f6c41380bb061a1bcc43886c904be114447288e70a5e1ca49c0876316ce0cb496b8a8690e314641e78383253d156e2ad884f89b2213c54883cf036614349ed88330fe60c3419283bb10e20dc4196882b104a2a3c93186e7260d21c626c8a91079e06cc28693db061a0c941dd88330fe60dc41968c24909f0f3c19281b30be60eec186884f114e2c1c4468870914f13645d0888d8366155c918882b162203cc8f4889d0ede038cc09484f8d920f3c19281b307760c3426c884f0a1a11445b29516909f0f3c19281b30be60eec1868b07109e21c69dd8b6e909f309419686c9036614340d983cf0ccf0c34a8b84508aa3142ca049684879f0f3c2a884d9109e2a440d9881b1726559c4158b11022e592444e455189b2213c54881b310362e4cab388290c16159c43843cf836614341e785510ace4aecbdc876e879f213c08b82d7111a1ce41e7835d1e86199c008800911ba537c8954667909e0f3cb33835d0cce3f42438d30d0edd218e07182e0909f156c1dd8863109e04cc4ea48638ab64d941dd484f836614349ed88270176564c09989d08ab7213c2ad94b70365213e2ad81b30a1a2a1c079856b109e21c49558374909f06cc543855b0a1a32fc4ea81b301e614342b58375045e2d6c0d985f316fa13645bf92b92d422dd45bd848b0c4e4f522adc84f0666156a427ca8706622a0a21ec567161644921e7c863079e10f45b38a852a9a0eea21ec3cf0366045c542843d0ede159ca7d43cf836614341e7884e911b05240a388e50e720c22427c76f0ace218c1dd81b30a1a213c9ee80e3024e042c08b888d0672490a446c863077606cc9678a86909f213c0d9486390c604cc9b289d3026606cc62a89d490c74d940d9850d27b620a4305930d0ede159cb91485f89f65cda26cc4d910be267226cc863077606cc2ab921310be13643b7856713aa045c19294fa90eb038cb8148638366217c2bc8a4490bf) (q (ReplayFast.packedGroup 6 0x202e007880a9133003c46c4897801e462a37dc00f0df5224e007958e911f003c9c1488d801e4dca442c00f2675220e00792908d5f003c3574869801e5e122dac00f0b69219e0078f1890b7003ca184843801e556240bc00f2dbd1fc6007885a8f93003c92547c5801e5b8a3b7c00f27191d2e00791448c3b003c30e4705801e554236dc00f11d919ce007932c8ccf003c3a54119801e046231dc00f26b118b60078b0a8c47003c93345bb801e48ea2d8c00f225516be00790f08b5b003c72245a9801e43da2d3c00f0b61008e00780228b47003c00a86df098e5c5a2cecbf117ae11c45f0459b95de20bc6704585a02e407c1448f548b030f34318457d869a58ec5694531ad8a31c4642846d19290d2e9b786d72236549458b8567002a14c4193976722421bdc07c87250696358cb72434b801e12b4a5385dd27d214fc1a54531891206ca281c5c92e4d11167a88f991c863e2c7c88db7010e16ec0644393888a341203ccf0500f20e4a26cc3251ff5127e007838500aa4674ae281b3002a127ca108a892906146432188170d3d127e24f84b982424d82257cd371a2a07c46ab449f870a0154ae289890b9a197c31f8641093d12a68068f09096e400a24fc05503661264a7b8569023e153a24ccd491aaa079c689448d9f3207ac74c4489ad3a255c32f8643084111fe74a8f9503d64022226c5651b825084267444583ce34aa03cc28500f10e4e7868e22872317a4556438fa536188a1bdc49f1f690d2e20e844f28e634dc68a8d7d03fa080c0178d4b0afe355a19ac00f3012563a18acd071a4e07c46a142599de6079c70e4249801e4b0c32f85ab0c7a56c2116c5a72bc2549437140799cda403a00dc7c51fba3d7a00ac079003622f400d8079002a08b44a6887501e647a449f8519224a1b2428685572b42246c124890f257e254c19a80b5065a199a124c557246220a48f686c90a1a568448d814302925ddc583830d2d26254a116c703002a584c36885572af6038c116401b8492006a116c1430292584200dc22d002a006c12c88d50aae0c3428692bb288e20a212cc01500360964116830d2f250966196833511720cc4458401b845a0c3400a856d04b20c5400d832d067a23d419ac1470292045c8fc43158036051c0a4832d0682261449a8869022e296212cc149002a15b4116830d028e0c541968341067a096449a81170be60c2c4cb87290a324494364886684b300542b68259184a23d212cc0150ada17cc12c8930862b005411682c5861a006a12cc22d064e00542d5859d10361992124c121045b0054116831d0a1a4f6c41987f32d460922116c14302925dda06bc50d269902ce45c85f31261006e3f88370802b02cc06b825911960c740a381492a9a24a408b87392d820c2c1ae8327065a240c48b81b325f208cc4c5836f113e1fa43e481b30b56167432f86f30ec219a4481801b002a5bac4bb80bd01523b0c116825711c102d639c96c0816700340a181492eee035c16287390a9a0034059910108c6145409a856304b215dc2d2859d002a092411786b72dca123423e842f0796382c9a586f3083e4b2405a95d10cd20c5419a831d087d0cd641f892c862b0c7421f88ce816b00542d283cb003602d406b8739001a02cc28a8259028e05141538315063a16144584315907e223a162c00d0166145488085630aee0b1408e8249089e10ac35b96e4858b003405991010b5e007c00a855f2a361bcc7ea9333058a440c18a82a501f90c560a181491e2d0b162d28015089a0f8c1e5425980f2225403c81351285035e03c80d7058a0962059c5af0b3a02ca162c1351129035e12c80d7026a220a06bc315058a096400680d7045e050c0a48375264e019218ac259026a22a2162c259001a01e40a38149065a0c041628953126a0ccc46a42c5828e052412c800d065a0c0403c82c512360d2c47c42c5828e0524006832d06020cfc19a88f484b301e44a1898f04b20cfc481425980f2250c18e898f01ae08bc1b687eb23da1cac581898b1612038c12c86c9241614a4b1288ca84c319cc22240d781ae0926090808081af035c0a181492eee04941244259af8a604c4be424980f2250c0a381430d3e06cca0589292a9a232a059c6e30165035e0068080816718ec77b4081828e050c93b80b280f301e402a81b3028e050c34f4079870a01540d98081064201e40a38149060223d40a38145232102ce71781b2810301540d9832100aa06cc0a381431c5e0dec834407980aa06cc18a814702920b7a032c7ed16221fa490280bb256e3dfc94c40218b2a50a200ec00f028e4e8200bc3270365003e00782490039003e00e80811f4e003cb7f8669072201941c996d704b202cc00e80811d8e035c2f988c111ae23cc2388020801f14c400e80811d8e096400e808128b20074040838f001e168c2cd80170a2e01e4130862d095242dc8588e0907b2226212cc01d071e0194917824988fe02047638138816700742b3838f0102580426780e31d8e2634b8188d2803b2234032801d026a003c00b85630e0a01e42cd85a30492020431680b3001a16b436d838f217e384485a909d07b20c4c48f98331e4902ce059824900aa2212059c0b301023c844a84249803a04d400e8065091222ba059c01d00ca0e3c1c98249016612244c9859b0b52160449d40b3816612bc00e80650b52) (ReplayFast.packedGroup 6 0x40e49b830d121e040c119835b058a217c19683ad184617cc39c8fd518410eb611982c5067a0c3442f835b160e2fba1adc7bd046724dc006830d06b630745d580f301d2141c00b823325490d6e583835b001a5a64186887286b70034ab08ce2847b166c5714103921e003411e840b02062c1cb024103921e102c1ad823d002a003418680f32c4a0dc4294852f0fd61fb48f68b110f524be43a286c91006005c2b3876d2c9e33bcb31876f09fe333c1d696cb02051ea628c830d06e21fac8f696250a5e14a4438440b86b608f449b8369001a0c34205962525f214a46138935100630a2205c00d25290d6e11e800d061a08d41ad80f3002e4a543d4435b802e003411e8235061a03cc1ad8b070f52221c1a086d119dd0d6e00b800d047a08d4b2b87eb23da159c28c81212e5248d211ec30d058a217c19e968310661fcc11e835b002e595c5fb435b847a0c34b41882923da5c0c07185f310be24dc1ad97c118590d6e11e85f3061a5a0c41987f306ee08bc2ab88c700c60b1419e885f002e159cb158bf90a320d6c8ef8b28847b5a0c413880d2e06038c2f982c5067a0cb425685770e7208f47ea8bad2cce59b4334867917ce005c08b8567089e076c205830b2a7a09bc87c8bd8847b0c34b4188330fe60ddc49b8b07141a08f400b493ba292172c33249358ace045c00b8b071269243e49e890f2d0620a48f6970301c617cc162833d061a1d0c36491250a322ef2487c93f127a24ec186890f068614343de8559176d24fe49e82c5067a1ef42f996832e06038c5de8bb7105247b418697bd099924f618680f30ffa0034b06493b92760da4006893f2c1624f249fc93b06d20f3c162493d801a0c344398c64927724ec006893d18c6583497c493d927617ccaaf82c492771bcc00a893b2ac224f428c96f5302e225c19682c5001a0c345dc8b332c4a5ae4294852f0fd647b4438c8710e8924f6006830d18b22edc28680f3067a4ee249dc93706d20034600893b0f7a2ffa49dc0150de6599429c91432b8d24de07b8339061a1ff249ac519002a15dc46693332e3a19f4316493184665e1a411c595104524be3408869272d24b6b41920f2ce119c6076867087df1a9c1f749298b9a197a181c30303b5249e2e681e0924310d42e684110cbd1cb644c841e8baf16dc1ea85d70e591cf62db83d90e79247e7388e2b050a3a6248ecf15202a0a14823491bad3a199248bcf4b1c76079c7ad4915a0063a3c0f58f8a92271464b724911a1961b54b2c490f8f7a316a0d9d615036507860f0916692130784be7424983c2092219ac335036512260f0848892070784b5f41d983c207620aec15d036519ae33581b290d721ac0d948f9a8ca06ca1adc1e106b509c613881b28237046c0d948f79c9606ca369c6d3036523be47781b280ab01540d9478183c21e02224c1e1089123d60f092c291e307848ce40ab83c202aa1d4c3a90365228645081b2913f227c0d9489b913606ca476c1e12d65076e0f081da91d7078481948e783c26092449c893036523960f0981e91c7078489748e183c25d8a46cc1e12fc1235e0f097d08fdf07843f748d583c24692330c1e10cc11e4e0f0879291a7078482948d183c2453a467c1e1187d23360f0922490b7216c0d948cbaede06ca464c1e126f513460f084d0918b078454448c3abc606ca41ed40b036520e60f0911090030784a2047e383c220e20aac1e102a904260f0810889c3078427047dd83c2447a3edc1e12239056e0f0815a8ca7194c0d94205840a06ca100c2010365053e0a781b28d9b078489b4203840606ca0fec1fd036507ee0fd81b283f307e40d941f783ee06ca0eac1d50365075e0eb81b282af07840ab425b83c2096a12ec1e104b9194632881b284a7094c0d9424d849a06ca32cc659036519960f086648cb7196c0d9415182a206ca32bc6570365081e10381b28cbf078432f424b849606ca0e9c1d303650c9e8969407036504ae19382350d9a04d40954799863e2002095ca69145e14744d8834101e61e643f487eb00ca02ec8f680e301d204ac4d685290fb91e66517973913611b361938235026a28bc5348a6713620dcebaf87db13590c9e09b823594c204cc11a43118e0a449211acc950d9a325411a81b3064e3184aa68af6846b2fc464a8af7067a08d43cc8ccc846b08d408b81e114c20dcc2b48481081e0c4431f903286e72fc464a82350fc62bdc19e81e11736336c0548b0706e633b23f1ca61192a0c7c11a811703c22e6c5f88a0d066e231439c8af711860c462b484811122607c41e423598c232545f8831118c22fc43f487e3046a2bda462cced20523252461d78719b5230681f8f11051a3d6a45fc72b063a476a45ec8990e4522e6190803684fb191c13e8f0303da3882458c27d1c3d191e3238e5b03ca3932323c1f303da3f4a204c40903e607946c244099b0e07b46e343f79cae0fdc787864703ce3c1c25b8fee87ef0fdc20488f6915f139c27c84f72d0d04fe41d813e887b19242d3400f801e10f20bbc00f02ed0576007815c8cd7003c335486b801e21aa138c00f04e1046e007811a82bf003c0af48ad801e2d1a454c00f16851dae007876a8d97003c365419b801e066a22cc00f08b1072600781c8914f003ca1b409f801e027a451c00f2b6122860079106913f003cb54489b801e529a277c00f09dd)))) (q (q (ReplayFast.packedGroup 6 0x12e21d7c20b00aa0ebc22b844505ca128a222c457015a00542228893075e1a9c105869303fa080c02a84ab09821334291c2cb0c4e0b3a266c26f0399130681a90ab1d1633ec7fe44ab82f60b2c14e826f039a5daa22bc205015a082c00a844511261b0425c4445815a082c32b820500aa1684308860d0dba005caf682d526c10eee177873e875f02b4353820b0cae194410280150c4621a444b83ad0ec2508c36295ed12da4d821d6c6232e850d360bd82cb0a450d2e81d83d520810bb61ec83d51bd50b167e182431d1509d600a889f0f61084638c84c50dbd082e090800d00aa02b4176821104161b2432c8139002e127413a82c485ef017ca0c42ed815a082c32b86590406015417b801705d90bde105834b002e0bda1a5c21108c6082c364830d19921d0a108c20b0d9202b432b86590406015400b821105da0bdc18682dd85ba1d0a17bc00d015a040c02a8659075a1574364830d157a1cc43a4886f0fe6293c54d42ed8d92003418682ed159a0eb461b8bc90aba12aa176c6c9002a003409c82ed15662ec461880f30a1a0bdc497889718660cb405492192b7d0bde61e83cf06ad0bb62ab830d0e621d2416ed44310d9084602a8017040a003416e83630422472216ec055040a02b46ac820b0dbe195c9a580170d921964101830d023e113c1768063058a040c16e85f3090630ec5e6855509550b76081800d192e30dc37890dc858b003416e8acd15362af419882c485bb0bdc186874310da21bc8e687f32d0a425416e42f795a24fcc55942ed801a04e4a1086bd01a624ac3b042dd861a0dc2162c00d159a2be455e83ad053f15748f24275801a040c17b8275192e20bc1d642758be61424ad08c3a8417081413041cd879e15f41a6833102062a7a072c55b01ca3c2c1418f1281cb0a0469640ad815a005c090820500aa082c8e48ba300aa08141a58121002e02b4101893f041609d48e482610b9207f400681cd01ca50849a586df0f521af43b1928b157e3fac23b838e839b09d42b491c904c217240b38d59002a1c6416382cd05da0a7c7ea95d10a9a1cd42dd81cd0c765d5416e840b085e1ea214fc3cf157e2a0411f857c84eb0984ae4890f2905082e02a82050696048400b80ad0416047c13087190e2217240b38d59002a0d7c1b182a5039a24dc27e95250dae4a2c329842f0b4e1ea41e2840a84170814056812104c2059c6ac80170696005402a80e52bbe508436f87a90ad21af4945820b0a9610d41af840b09820ebc15284fd078e16ba105c121040a02b413095df0b924d2c9a881671ab2005c02a82e9162902b600b8121069607f4102820300aa40ac056811f2846082c14d896d06c24f842d086c30d8a57241748760841725444aa885f041600345d182a104221d8c39482750de2040c54d4275861a09d40818b05212909d65828bcc84230eec7f540ad824a047c02a80170696081409082750536181c10181fd058e0a8414e902b2292167405685032242004c00c82c4815b0154101820503fa0d2c090801704ea0a6c14e82a1058e181c81591490b3a196c20e800d02720a7c00a895110be084422b871d09fa4fa4318888f1e9e0f9431983eb015a111222bc4cd12a2147c38d89610b26118c34d840b157e103c22b459d8c0e003432e97b112261724a3c89610b26254428f869b04221672303d4871add0b161a58055001a048409c95250ace1c64163801704060054435842f058a46bca3442ed8422181a13ad02b05da5d9c13a86c52b9215a4448955526660d845d1885e8b2700344398593127a24d24b1d4d316d125867ca8f2f051a42fa4abd4d3218125567a88f09051a40324a9c29d00ed25467b08f15051a411a072c34b01ca577a4a6d4bb2a65252627181670e3918ce28f84913079162e2db97a088af15a422b86e10016437a265d01d0c6606347aa434b89960814090834b26dd132e10284cb0b151ec635e94208b17015410186df2042162c84144cb8ace04849b0936f2b9644fa0e6c6f32a3a00540b394830aee168435f81cc886315dc14d82a523fa55fc44d41cd85d2228a072c42f083a07f4102820300aa073436f84310996162c85a900d1f32039474c458b99ca5e7411c86d10daa2fb2265cf611cd63f7c072903a886305ec16a41cd885610c4217865b0242133c265934b023e115a09fcd7d0d2e35e2056c171015a383c6f18dd11b1a00bc2bf40ad92b607340568e8f1d2e39240a6813f0f590736801900b1f3a460c0a640ad810e02b43c387830f621efc860858b039925162188d5e85db0bb49cd49418d825d5249ac1bd12690cd632b80152e4e1b0489f8519066924febd48f14927b033409c4937abbe1c64ab44935906221ca487c567095a048408f95cb1ab2452a443c12104c1220e15182ca90e7141c4398103167a5db4598487394f65db45394871818e04e2298cab31e8e2b2a130c2611ed214c482d4633831e40721a5d3610c665c9c28c834a90bf42b47c1828d1e511ea67c88f2d050241623a2cf9121760a347964531851a3c72283c00d14fa040c59f440b801a14c4081840b046a2b742358aec88170034283840b08da2b6a283c47708de2b5a205c00d15d6040c64243ad801a2b940818c7c86b73f8c141900c8207553408142c58dae1464256801504620814329889b06965794b688685054a5742119c29b1105) (q (ReplayFast.packedGroup 6 0x72e0998043095a4cac2a384b301de51ca099c1330076089c0e54157812a008a099c4e309da10140ab81330396238c314946b0931072e29a8547035200b409341c79a0234441428d0c835312b425995e682af12b425995e709da138c0ab840508021ae446981a900aa034413141578a8e14d40ff81268267055c099848f09da138c113803b080a234c0adc9890931055e2a3802d28e600fc2a3924728e504ce2a18535086901e60d48724803301540ce815700f2071c02a87e3064a042400486ab27be190c00c8567123613940ad4019838e015403c87e3064a042400c80090266190c33285c901de21120e3c38702af01e402a8157064a1f8a0adc6430cca17342e488450eca03bc0e584ad09e1055e099946100a904ce03c86430cfe015203cc0790266134c0ab805509c2583c0ad81ed0c8e071c458805503da04cc0ab807909a61384b07815b03e609f20f6c1c700f23fe20e3c07900aa071c9ce81c700f204cc269815700aa1384b07815b04fa397a0adc0550fb608940ad41c780f2015409981ed03ce40b20abc055026601e40e3813300f2015426988d726560fdc663407982660154192890902ae1734862811f02aa1b3446b800b23b209e403c8f0504aa079c80f425580f239e20b9c315072607ac0f18d0a82af01540998383116504ce1c283871cf6055c01b805503da04cc0ce825507661f7437088d70e79055e1bf80550b92055c08b97590cc9055e02a837f0b9219842d5803703da0e1c09982b70766055c3ed8781000e05d40b942b780aa0dfc01b838702660adc3ed945a856f172433085ab03da516c0c88173856e05cc7f3467b9caa19ec74045ab914e16ac33247c59a6a34dc2a747b1a04a07d47ad4765908a036c0e5474983de38e237ecff10dfa40923a1cdb303d2373a39ec4a913591ba606d802289e3190c1d781da85db0f6c1769072895713c427684b3095513ae27384eb00c11b862e6803f02ad1af635b84d28d47190c33fc5cd0cc919ee0f28e6487670ecc02a466382120024b9d465582aa134a325cd450ecd18ce28691d52d050c0e33d830287c31bcc2b1851d07c216d439246318de651e444b462d8ace18b222cd6eb0a921a0424596d70eca1162220c49d23fd02b62068467067a02a4056812f28761374220461d8aaa5b9a2ebc6950bad069e0f581a68b3b13cc4574593802a22f2116c59704590b4600c82d08b074574269402b80561cf22adc7ef00590ebe36283ae85e3051c178451b918a00b2277c8d50059134e717820689a30a849e642e982921b042d341c9a9760ba20a2c145039113360bd86a288b3116445344c1ad4e2282249c4f509dd0dce0548361aeb65a42172c67f05c903c61b081351e661cac05580f113e226a40a08a4281e304d41b08f330ac61fd438180f10e5615741b9849310f2200c4d544939006267a1b9c3412e110d8609a80ab06e60d844d9437386e6267cbc089a886c30d8424944b994aa5bdc4d944a386ca4c6a249cae706f30c7443f40f181560de479989a70e5628dc07980f113dd0de656f8361194d02ae09a8493015644044d640ab826e0de409a80ab146647ac51886e913f10de609a837923d6128c32c831f10fe26ca251c3790cb21ba418f8cd719b10de632c80ab23d629ac4da95531446045c18f86d106f2115e07182e12d1901961a08064888b09b41674379801a1584093406580ca5ce20e3c8011c5d050607980f08157071c09a964323d61964055822f06f227ec52a89b302820c7c5108b072f0e283a1bcc0ab0926212c2748135038e440432c89ad088a08bc1b487290e720de422b832d0d561d9a22bc36d0f9e1faa222c6ab0ec102ae00685611096124c88080ab0fea196422b84e30ae613a43b0867903b611140068e2f0cb1115e32a801508ad071e09b884b09d2124c88085610fea00340e384a3085a1b8402081272c1e045cb3244a38946003424985611096196427484350a921d8435588c9255d12ae03080228947003424985610fea440432c8445a262111222bc8970c3a1d7435d4445886a152c4008126838f04d432c9643001a233c58380b919ee0de475889ed038e284a055c659026a212c28a851b09c604dc2b08493001a15cc12d978902aa02ac717443d8bc6198a214c3d507b6372c0f48db087771af436e43af85fe192a1bcc31f0632284a1b0c55d10050c0e20786550f890b961e286112621047e08f812511c2242435f81672fd222442e884e112820b94268803b0012001c084830306160cac1c19346860700341bc8139017a4e9a172c2e5033a23c46e0948285e3177421e42e5abc22312105c1ab2fcd081661d8c370be62aca101c2f1060507f62e28582839b2a8c5838ab2815b02ec41387a7101e56fc26992de81131a3c92c402d888a02b4328820b06c21b0400a865705ca508c44b83bb1126140c28c8167075e19640fe82050406015400b85672ece44840e68013003203e421496d1268602f468b8d471a3e343c6978d6d1aa202240168962888b082c1b086c1002e57b21b0c01705ca02b432b8205002a01540908897039a217a19ac019002602f2162cf83058a42a2172c20b066a02b4172977d0ca225b436283610aee196400a86570b42210c09293f4866b02b41058335040a12e203bc2ad00ed01f61e6807c86c30814105805505ca0d8414d80ad066a) (ReplayFast.packedGroup 6 0x12dc34d84a707aa26b474d8cb5017e100a072c01b01ca38cc141828504b1071e205832b022e0494223812105d603942258d1d03e2071a225c32b0242102c08b812505e620e40b9c32b02e60bac6ac444782ce172428d88ed0c8605ca205c3850242049422584470816156c28d440b870a0484092844b088e0cac08b844d119a102c2a78489041d102e1c281250242112c223832b022e150c473819d081e10ac216844d11e22c1c205448991ca2222205c38526c209843a282770816004c0058b8508051136478819d11ea0cac08b826105d60bbc4aa848d0912150c21686410856103c47388ed089a1a1c3a28961044a102c34a910f19c912262a787c5051a3482223c32b022e139429e853f0f8a348c223828d1afd112e0ce8385024a0cac08b85cd2fd2072c49088ed01a215cc09c44478b9223c424486e285cf35245a281e303ce340a101c2e705d6080a21fc63f0e7d10e600a86d70db21cb41e485a688630cb4ba38ba2840f4a7410343f78006524202fc05f00ba602cae143e196822cf459b872b0daa3c7a1e5c19529cd0e863d88e62870f280409c817701ea01fc51886eb134a1f7c509817700fe28c428986d10af21c244b7885523da569488988c2837f60242d34177827205dc4d68a330e5606fa0bbc7cb07423ccc5178387144e1574519872b112a26941e58a010dee27b41aa8c7b20a21e54432887b14da1d048e3828b2d224a640508511144a43940bb43a1874228a21c3c0ab145e28cc1f089a507ee0e1c95b43f7934a552c51943e1934a28ccaa580ab0f96269451780f30ac628cc1f080a1070e04ba1f0c1111426042c28e80ab074228a444a978b21fe13e4276808b10150f2e4d28a33238214a490043a1874226921d9c2c722290e86519872b028227b21c3c7ab10fa60021bfc9c108e227221bdc37b14810df60a5818686f7019c4e7436d890631f2166ce951c86060472442c98eca246215ac6230ec10a660fa8d12851f23648bf427d8aa60b220c3cf951e7e061c6db42238e3a088c38f42639fc63c24142900c84ab159c48142259f2e402c0f58e9683ff1c3c64c40b98b32565a03fc137017208940ff807f04aa098c12a81ff0041098eaaa86e284ab01fc11286f30ece5d0c99987350e6e1b8c2ca825506bd01fe2b1851d00fe04d400a81ff0de6450c13188a3059a0ad2131c51d0aee00340ff8015044a158c379807f026a098c03c87c10532450c2cf85e70e5a4b14163817b305e5d7493784ad096a08bc364837d06fe3f54196837b0122038c263841d070e33dc13e836d0fd61f5c14783a121210e1e1c38ed11d3e09ec762438787423a921bfc7392c1e1a3c00892c886fb14742bb800d03fe1bcc03f813504c61f0414c82c70bd21774096975d24de19a4231822f2ad210bc215841d2a36047422787390eba2e8c1bf8cf704fa10fc8428df11f6e00ac843437b8aee1d741af81170612230c9ae42cd83fe04d403f8263058e0ade379864a856b1e24131425580fe04d400a81ff04c61a2c16390db114501e60d28078825b06d40964249aea6248c392407f80fe02e628e81ff04a901fe28e81ff044a0adc05c956921c20ad438b8137026a15dc124807f059a0b2c41889cb160e27044cd89bd138a1ee44dc42498a3a0df42c381ff044a0adc00682490172081cab4842b21c20ad438b82c7026e04d40ff837b1dfe3094906868f0cee06f21bdc57705f20d7a15ac00d049202e410382b70a3a0df42c386f3026a00540ff85770e4a199c15a84a508561c8417c876b0bc6185403f837b1382266c4de89c513721ee44e542b5802a199c28e86f30e4a15dc870881701260ad499940b98a3a0df43798225002a003405c8725070e1cd439b86732d4a583a1c3c37d01721474379872503fe4ccc2ff87c086fb07fc29c8907266502e611289230e2e09240fd82b70a3a00540ff858706fa1b5ca1695692092107444d842f08560b1c0c98dc1001a04dc09a80150de602e41c34393863a0c5c61743878aee03ac08e854f012a1ce401183c90bde1d745d1837f04fa08348428df11f6e1d44843437f9b36386476c8eb31db6021c2c5437d8a3a089412486f328f200540ff95692906194c2d0868b11450c5607980f513410ade28e82250de651e4ba542498a3a1bcca3c81ff049109e64078446844b25fc00a82250c2a1884451863d002a25fc11286150c42228c0ff851d0d160956a289568844b08944bf8279044a25fc12a851d0a721ce42a685452a8e25fc00a81ff06fa15dcab485c111da10c41af4279a2da4cca12ad16d1dfd08960ff851d21c255a20ffd75d0de607fc39c95f283ff00342b1801507c21474bae85b512fe04dc318835f302e0a8c0ff87e303f604d43fa807f065a590c05c86c901561a4c3818255045e1ac49999259054e583c00880e30796175413c827d044a36046c88d930486367213ec31d19ed09e603f827904fa0db43f587d7051e0adc6de81811bed0ade225843884fb01fc05c8cf72da6366213cc2790fd20db467b8a7516762ce41b08b3684f302ec4cd94f5137909562b1801507c21474bae85b5026e18c41af9817054607fc3f181fb026a1fd403f8831137e266caa689bc844b0c74b6941ffaeba1bcc00681ff0b06134c01f926083ff1adcbae41ed8a8e01442d741cb9ac206940aa8200826704cc0e597e90059))) (q (ReplayFast.packedGroup 6 0x79480441a5a0760794801419da08207948034137826e158c05585790fea06940bb80f1148229344da819d1e66295c4fe833d06e506960da821d00fe06fc055807f2c86158c3fa81a5135a1b3c31b85790dbe003484e90b5062607e4b37421d801a01fc2b187f5015615cc256830d0a2a4404b4e80810d524a8444b821d162a1cd436e421d822e45241d6420b9346242c4d041b580fe06d20fcca17105e06920f5c00d1bf5078e006902c806f003401b417d801a515c813817d1ef9072e36d82ba837f2c1c0b241b5815615e44b741a5897228fc52589b314aa06944fd41b1a6064ae20d2c33d06c106763fb8a6a83231cac98b41638ee2058a0b3c3cd0b9d059600683692b75048600681212899052e6d581f51b0d04960069460824300341d081ef03e638ea08fc0150b4d040e0068d3503d235a206fc46518d61e7c63e40c986fe270a015d3c7180d006626582e6801b003406f800d00aa00ac1c0811f003100ae0158385001900ae064800d00aa00ac0f390208193040c064800d00aa39ec00cc22700320552081c00d04ca0e0473d40c98192003406fc38504c90326006805511a2047c0d28e7a806b16fc101402d8096082401a400d801a00b201ac5db02c900ce38c82d4805707e47f64027810e078a006c00d0655006e1e691e0802f457cb61400d8242003400b81f91e12006c78081eb1c55006e00d800d002e045c01981f92fd2234c0908f091b4e3cac79785b71c56348c0e580870192173479686b7033a23b200dc265218a003400b81f91e124cc478a400d802e003400d811f04c9006e013800d0dbe1c0c00b83250036096c0bd802b2fd233c446981a520fe41dc01a869301be17d420e890881bf00cc6f74035802e0c94c17402b864a005c00d825b02f6009c006849b01c6045c0fc85032906059c27788c50f26356435f841d128a457c35a87a9122a00d423f85d70449006e013800d0dbe038c00b8325003623440a582cb0a064dba00dc01704ae102a006c01703f200ac34f85cd01c6037c177822729ee126408b832500660034092801b0272452433288912a1a4e9a015c02701c6005c1928033001a006c09c86b504ae0554081826126c2254c1be402781c6005c08b84ad0ace009c91a84cf09ca5fa413082ef0705009e2b384ad01c6005c08b8325006607e400d80270896549436c88e10842099435a91490d6e1e4c1c181bf08fe08941778587256614fc3d482cb050206647a88db71e7e0f6c1104027802e006c3498033004e5fa412a811f032206944698def1f6a41dc015907e804f005c2b38117003612b401981f904ca1aaca1194210d6e4acc35f82810616009c25340df83f2098a00cc019285e4762019c033036a39ea019c121036a06c41ad803300765d4c10582f31246166448f82d50446005cbf5949c80670d6c0da81211c563454721853f051a3a6436080df04ca0a3c0da81210a7e38ac721828d1d3200cc1ad81b104ca1b044b68e8b1c8607e472c82cb2fc60a4414e8e951c920b342ec92dd043a52e2132c1f904c90d6e0fc80550702082c34f41b183f206c40d582658d3e00b20dac1b500aa0ed42c541b5873a07e434f8385036906fe28e936f037e508a0dac39d03f21a7c21083b504b606c40da855b0b921f0c174848e836b0e740fc869f076a096c0d881b506b607ac7bb41b5876a0e740fc802d0d3e06d435a8265093e096a1dac39d03f200b4065869e86b707e47a8835b12aa036c7f697f52fbe13441ef439d8076089c01642f383561c4a131c263123e079c48e42eb810a080a0fcc1f90059080e017895683f313641da864306560bac17981f909de059c28d85690d6a1adc10181090cc6139427a8011073a168c6ac439d801a1c942c3839d05950ed61da84d9095e190c8d384ef02ce0bcc2b48202895f0ed408f84ae876b13640fc832a837f00541da8519037d161e163814a83f3161c33181f88b17003409c458785d6221a29fce711c860a04715451da6de5c9c9b045079af64fa2278c03f1ec5138641a905c896b190c32f430d8d6e440216ed08305163c8a12ed7b51c11052e00b832504ba005c192825b01960344062812502421bdc18681550d6a252435584a70296141c08198130d920b72253c2d71a6e3a947c88db71f2e28ac0e88f50894b14e435f9048891f04849b7448d891a37fc84f83d9214912362468dfd07b64282246c3d70df1122653a8b41167e596c595444d8cf63fcc7ed444b8dae604a0ebc6d70db21c140eb85a682070c34283891114f6040c59e419d8ad20672223cb31163e286c53a439d84ae04e21c1d15f12750d1680c8ecb20da522c7d742f7a61a2b8a178c50b2d0a473c413882b106614ac40688250fe61c241bb94ad06e10b9e6f68dd51b590416b4b852902090a1636892b4850717148b742598c461da211dc2f709f9078e0128096838f0d74b33876d05e23f420b9c5c31671039639583448037102c072832b0036045c092815b931224a4a7b815b229103961c1849e8037067420e840b0656045c0908125088e05cc0e3801b05ce239c47685b30b96572c07282ef128a078c460823b1c623d747a08f59010e0f54a4d423b851a1d5a0f1c121047607c40f1828d1c3d08ee09080350816245c12c8e1d1c7238f425b83d5073a1a6c3fd8c8f0da2210411d860884b3079c7798f4d1e92) (q (ReplayFast.packedGroup 6 0x93c4308cb0849f093c2f98cae849f0154636824f067a2f4a127c05501e614340078cad18da15acb508bd2849b03dc2869504847713b42ce42338d660772113c17d0706062c26c422380aa05b40b782d2843b0ba427a420f841e102a06fc0df0119083e146826483d73f341ec8fc483bb12e40f583d70599039e02a822281bf0a241438f30811b3e64247828b1e0100ae12d86a30249003e06f86f3041e189c38e80e7049a15dc119867d0d02087439c8117001e0c240158295049e0234a5e80bd037a016c7cf84fc8057087408b87390aee037c126820f0c4e039c379871d046619f400783090cf21a4c01583b503c60aec131823b051e522c0ee81250012089a11dc7390aee520411d402b863a01fc06f824d041e189c07386f304661a0410e85770e3a19f400781170e720c2412482a501a64e9c24e8093089e00aa152c21d01be0054126820f0c4e039c379871d046619f4340807f019a01d444686d70055092602a8138801f045c00a93cb001e140a10ec0df041e189c00a821d0cae225c073835e843b093410e423380aa037c107862701ce0ada10ec44904b5083e02a824d002a037c379869308860b2c58382330e3a11641248eff2666083c19688830a721cd425282a728f2520c44983c1078a11ac10e91af1062171407182a503c60aec131948b051d0a9602a8393063a29d425f8b308493037c379947900aa093422182cb160e037c379801504661c7433c807f08b21aa4340867d0aee225cba5972b05d20a9436b84fd08d609240fd81df07a6176a124c0550e3a04e4110824901a511ae2eb92a688c3015458e8313163d1166467825a84671c5c30c8233111d110e00a80df266a1a9c434402b80aa00ac23082bc849b037c37980150d5e1c7412698170886234446781f88887094c36c4281822e13d2126c05501be1bcc00a86af0e4a0b2c0a2824c81bf037c18e828108b2110c28c846b0daa1b74132446b80fe0c7466a8be908d6138c62c446b80fe2c1c60e8aef12621962140c45901be11ac334831d0886037c28f85190de601fc27f86d3260e0cb414083710e321fa4132880d0daa2012369cc4318b231346158c5289ff1cc427f446b8886037c28f851900fe40449998729063a11ac27fd83109c75534577446b9886458462c445980aa01fc00a84590271110e06f84ff08861ca418e93168887037c28c8fd5065a110c1a1816088873f5419693330cf2037c27f84e30aee11ac2ab844288d70c8432c4443a69a15a4117865903b6096a0b0c31d2f21037e28f851909fe1bcc03f80df160e1ce4b75802b80aa0af40b0802b18dd0af602a82bc82c3015439c816119062f1c2218aca82c3015436a93c724ca11ac60540df81be0516190803681bf1b6402a807f0a3e005422c86590cae19440a286a901be1b4a0a2c055002a225c273933310d205840cd814511051b7638c82808db3015403f81388da71b4c38c907a8da7146416690bb0daa015418b8c348367092c0d981d50fe114962b3812689f701547ea867f0a490dd61a084fb06e91b363668b2d026a26ea366ca7100aa2cac2ab831d2f220cf458d46c180aa0b2a35fd0311bb20f6481746bd8aee083c3b091490c451ae600a801100120f4c28d45898a96049a1afc05506bd0876379857700ba228a081c103043a153a2b0c14703f111f62b0945108fa103c28a9338801b00342c446b7801a1bb2270c00d09c11ac600686bc838f00340e3469f801a5122226c00d0899081e006820685930034164468f801a1bf2343c00d280119fe0069138894700342514655801a19520d9c00d036519ee0068d668cef003499440b5801a02d22c2c00d0b090206006808084a3003412841d9801a0762333c00d2365199600688f88b1b00342c64661801a3f42138c00d04e1046e006811a8c97003438a4647801a23da31bc00d0da518c600688ee810700340414099801a0262310c00d24d90ea600683a8898300342604609801a54da193c00d064d17fe0068eb88b0700342c142df801a0b7a106c00d041917d600688668bb70034bbb45d9801a5d622ebc00d11951716006960e8b870034a3945b5801a5a9a2d9c00d291116c600695708b57003446e45a9801a54222ccc00d28bd162e006941a8b0f003491f455b801a4ed229fc00d1169147600692788a3700342d844f5801a16a2277c00d1c8d13660068f3689a700347dc44d1801a39f2267c00d1da1132e006905e8973003484844af801a408a253c00d1da5127e0068e828933003484d448f801a3e0223fc00d1ef111960068d4c889700346a74421801a35aa205c00d1e4d0ed60068d68824f00340934307801a0c1a182c00d06090e860069092873b00348134385801a418a1c1c00d1f410e06006902486ff003473f437d801a36221b9c00d1ef50da6006906086c300346eb4309801a0c22180c00d06010d6e0068ff0865700346cc4325801a3b22186c00d1ce50c2e0068de685df003475b42e7801a3a1a166c00d212d0aee0069098851f00347de4281801a41a2132c00d2139098e0068ed684c30034844425b801a500a02ac00d1172015212bcbb5046909560069093200a07a47c64225881e5c4a110c00d09a5087600685412a261f12081c1031a9107e6006945a83cb0454b7d405d879213f402e85ee837f0034a308658836b06740d283d52086) (ReplayFast.packedGroup 6 0xa5c14c8561113216b4093804104a204b40d142998fc607e214bc5cb2fd2049435582970d5a07e214bd7e903f20ebcb3e8586851b1ad409242658fba0994134c2691a2a34dc0fa842084d310b413442798db65a1a134c43322be1f1414c83b484cb1f740fc85cb0fba051c08487e3001216b439d82ff04ca172c3ee934b0b0d099612892870bb6131c37142518a3e49320d1d2872302173a099c4ad026644c2064c00f01c6068c13292cb04a2032413c865904d109e602a89c706f65404b69833f117d09a6bf980650cf6384432b82892be236da064c251034609941e9860d02b21accbae86590d6a015400a82210ca2224c0ef876d05960d1c064907a84a301540d183d3001e005412982510c1a056411086511126077c3b682cb06ca133459784e084a3196412981a304ca0a5c965800f01c61c7c32b95f104a2254c2c342658a3e189407341a3801e126c32c94832af216840d1825304ca2dc4348844084cb5a94129870b290616840ba86592af2140c07192cb04a20194a4185a11bf25d040ee907b04d20f5c83b425180aa0194418867b063a0f820d1c0550cb255e42e496a509360f4c00781a304a2077c35882212e0a1ad4032800d063a05da128c49b07a61b8c2d08123002a045c124857301563ccc20d87c8849f4484128424d880601920d9c9a12f86268a0a0c1410a5e02a40a08c1f21ae14ac3d384db04f106c620781a7a68a01920b0c1b10dc904e602a8bcc81af17f42fb81a6814f173432e406582c20adc09c80a704ca590c032968310661fcc06b8ab514b62a62053c161014e2b720b0c1b3014e035c0b08c4483670574032813901ae06cc2f9800f188d06ce15b833302ba5eec0324139854a035c624813902c3553415b4139854a2b8206bc2a5056e06cc0b0813901ae2b840078ade81af06cc15b81610272035c126800f17b109360d980d7054a2f6a06bc2b7067a035a0b0c2b7036601940538add10362f5c652833d0aaa05820d9c0a7026a28f40aec135026d035e15b8c4b00c902d641987f311b5029e0d9815d026a019406b8a99022e02d415b80f5014e5d242868ad50fda49042e1415d82ba035c55a415d82ba06ce06b89a682bb057405a92cf056d02d605a8aa501af02d406b8a0302ba0adc05a80d7140615e42b68bfd049e305c1c98ba681af035c3bb82b681af035c032807f056e04d49ca8a3e81af0a9452080d702bb04d403240d7854a2b8415282b7016a306419c815d049902d605a82a5056e035c0aec23917b5035e15b8325016a0a9409a8a40816b0adc06b954d056e0c7405a80d70be6019409a81b30fda2c449f880e302ba0a34b3a8c40851b02d406b85f30d0e01920d9c2b706ce0dda0aec5f300ca1fac3f691ed16224fc407197bd2441035e06b8b071569035e05a93f3051a019205ac0b5056e035c0328a9904720c3206bc07f15bd02d615b80b500fe035c6238383107d035e05a807f01e625942b186ff0aee1a4c39c9667022e0d74182826f23d232dc25685150abe16ac07687050db613f41e38644816b0adc032838f0ada035c39c9667022e0d7405a8305060e09b4137864907320d0431883c5047e08e459082c702ba0e240d943c5861a0ada1ccc2b7061a0d9e1b382b687270c742ab88e909ae15621a0c69311c9035e15b969f056e019418e8557056e035c1a082b6871f019415b8b07188e1f4c1c1c23917b10d9e11c89ee868308e45d942a586820a3415282b686830de415b432580ca0c3634196828617038c46142b780aa2b141858c77061a30bc15b836700c90c3602a8ac506160e3c15b80652a2e015415b8065103631ac2aa972524610c2e02a8ac5056e01942f98c75001e2f0402a8c7300aa0adc032830b1036286c617430b80aa0adc0328c6b2d8e1874413882d01762124b9280f312e90ade02a813514490a96032850d063a064209cc70302720a940328b0727662a92152c5f300c904e609c8065056e01941528138856f17cc5704139997a2b7c0328375147e093c6539567104e5a3c5ec406580aa31c415b8c4315b6019465c882f1946093c09c406580aa0c2c63882b71886019456d430b801e28ec5ea8adb00aa31c411a831d056e310c12788ff19450c0e18995390472557215bcadb00aa5534638406594762f54079824f194632ec1a0872b0f32019441e856723d232ca032c0e300c9093e08b881b0ad2257c127881b056e08d2178c341106d093e24b8303049e2f5407981170ad2049c07192b901521e943d387ab1622203c43e93f11972003c1cc8cba856f206c5ea881b022e03cc2b481270876240465d824f0e7248bc2408e51112109961328adf056e2b6c03f8ae101e21cac56e831d25522a6215bc2f115ba0adc552826515be0c7418582c7125a29da185c05505e20c744d3824f15ba11bc2bc836909421074b418833061a1fcc43880cd2ce20c9409e830a85e3099456f824f001e5a0c413920515c21cac5708a992536521215bc9a7026a2b6cb4188330fe60c741b8833715310996127828d04ca2b643678adb054a2b84b42855110522a948f6968b156a599c54c8669063a0bc2132c28d15b65a0c4158863056e159c153826515690ade2b38adb0a165a0c4bc882b156a218c153c117024d0a9694180550e9a0e3a146c135134d09961988a98849f093c6558135146d093e56b805518da))))) (q (q (q (ReplayFast.packedGroup 6 0x2c445c6931301fd10c6218825e8ab338f4709858f1c5914e63598fed1cf641dc810908120f600c4211857e8943220453c85f3169107d60f981f51eb1083e57184bf0936128429c90cf07c1023604680df041d14a633181fa840b0c5c102451590ae0e4a138c5b504e109a61348e02891b0e3c233847109c649d40324309822e0c221e7c48d0499094e0a28252825b15a40968b8284bf097c2be83ce8a0b0d3c36a82b684bf2a4c12f83ce89b3154c97844d3862629ca1b7c57706dd132e6d18ee507b23bb20f5c1eb1b89127616a840488fb41147778e971f9e389c22bc819000110ee18e847a880b553c6f743bfa06e0f6481e428f8a32465438242099c12401c8208e931f92000410491290fa20a3a13fc27f20b10e6636f8fdf200e40341cc9008873b1b7c7498e6b1d2a3a641ccc69b19c90a3e0a9830f0481009601280010f0e1df41478f9d0afe3f3a147c1830c05098e166828f04c6078c15d869b29150a9e07182a6870f101403243858dc21ada1b7c739022e2512113c361044e0e721b4c83d0a6e159c3aa83b1268a543218ac1350171031606280b8806700cc38b974b106233cc15543038b92084a174c48f2e061ac2160c88501710a161af8715013d098674b8eef05d63e5a113c3d9095d05f60be822709a50926265836907aa0e12119c2330cf50036201800d00c908c624e8064842757ac110417786264e4a037c06f00c902e610581770ad6084c12482312cea02e44d64231842609242b585f30ae5084e36c817684170c7401b41b3a4be4b9a09bc3bf00c904c60968658817314542bc80150ace01fc09882490416144c05c873f070e19c437f813711521c1c032885d258246b42b0929901c6146c9108687058102e603f820b0492084c28a82492bc24d4497c8231065a02e40d982e9269619fca764137826e15e412485590e7e0e1c2fc88a900c906ce28a8249046202e4174855b036508c618e84568427488407193f10f2e47b440a420b8da209220d9c1b3002a0c744d1820b0262267c198826084170924a6a89b4836722dc1244131826209241cc832d0ac604dc0d986ff06ba082c4d6821301e6553497089eb01c659dc08581268427268cbe983132aba5a2a105c249026e4be44d1899f2fa60c4c181836f13521fb445488252a7e56720d9c399065a084c97c8563036626b428a820a836706cc367954d25c227fc07192a3024e214c085960284270cb439c8231135a10ec36781170a2615e411c82130a0a2682109c6cf105e084c9708a0501c6170a118c117062a15e414289a113d2279c4808231140d0a16289843b04720c74142443ba5f2267a1ccc32d026e4be44d841318af21cfc870856b01e60e6409b855900ca10ec2e7835d0b3a04c426c945109ce43fcaad847c88770a441c342498876288412481370c3226cc37c883e887710ec53585290dfe092409b8563114a599c1ae89b30cc2156c07991e90c9209b413789ad095a157c2d580ed0db6008c4ac91028a53186418e8a0f0c3209244fd81370df238dc3f591ed01ea26cc19b92710a5e14a43a3443b9366092430c81370ed210ec4fd46eb83aa074c3a542ed85da41e218fc31f2fb1084e1a786eb0a2603cc951910910a602ec3ec812f042624123b4c579025601fc533415382a6009a02ac055298100ce02a8032888f0154223417380aa05ca244c055091110c602a843082ef01540bb436d80aa0db21c3c055070d07fe02a81fe839b01540e6444580aa1112102c0550409148e02a8522869b01541a644a380aa128a303c0550c0d14c602a85308ecf0154438476580aa220a2bec0550af91d5e02a884e879f01541e7448380aa120a378c0550de111ee02a847a8ea301543da474580aa1eda39fc05512dd1cf602a94fe8e6f015457f472980aa2e8a390c05516291c5602a890c8e1f0154b6a470980aa5f8a37ec0552fbd1be602a97448ddb0154bce46e580aa478a15cc05505711b7602a962e8dab0154a4a45a980aa16a2369c055128d1ac602a8b3e8d5f01544a746ad80aa252a354c05512851a8e02a8c148d230154640468380aa2ce233ec05518f119e602a8ac68cbb0154604464f80aa31f230ec0551271186602a8a308b9f0154500459d80aa284a2b9c055145915ae02a89a48ac301544df455980aa28ba2a8c055191114e602a8c828a57015464544ff80aa2f12271c0551591136602a8a2889af015460544cd80aa321225fc0551925129602a8c3489430154606449b80aa3232247c05514e911be02a8b3c88b301545a0444980aa30ea221c0551661110602a8bfa88670154618442180aa30da16ac05505a90d8e02a8362883701545d8440b80aa2f0a204c055163d0f8602a8bc6878b01545e443b580aa2f2a1d7c05517490e6602a89ec87270154568438f80aa2b321c4c055159d0e0e02a8aa286f70154565437780aa2aca1b3c055152d0d9602a8ad285a70154169434180aa0d9219fc055193d0c9602a8c1285ff015464d42cf80aa325a165c055191d0ade02a8bce854b015464e429980aa326214bc05518790a3602a8c3884d3428c1eb90a684cb0154184830704de0d92128c05505aa0b3c0de829d054619fa0d2c40907b206920edc055059d068e00786de825b04b432797e90a82151c2a6853b03b607e2096d7e904d210cc32785cb085e0994bf4828d024a) (ReplayFast.packedGroup 6 0x31c04a4297815a0a5a115c075028a092c00a80ab08fe02b429d85470a821534103814f0b5e0f0c115829788821ca4625422b8dee465407d415d8ada04aa085c51d056103d65398443015603d4165807f06f22cd207ac4430167124405540ad81ea0ddc18a82cb0a1a0a449ed97250e52545a055c31501560a5c05640ab8b5603d40558aa0815b16ac05580f5180502ae05680b3158216ac5de833d0156038c46f82ca815702cc5de80ab059602b60ae8351025502ae0598ac10b560cf407982a1189e02ac2aa80ad2462315c41380bb025e028408581b302561a04129845c81670c5416585f3062a02ac1a8812b059645040d9851327b6209c406855705422adc059831f1572119c0f88231045619a49fc932501421374ac480d2845716ac18a82cb22821714115431f826e12149c441b38a6e1622059c0ab06a204ac2d583150596144c9ed88330fe62a5418f8827101a155c1508ab701661e6c539865703662ae417286810b7608ae2188c4a836711c47568b81043608ac0d94351821602aa150c5cf05420d44055810b0256450409886b686a314342b48463092a02e4973812b0bf21dd4927882b0e1a136c41287ff25260f7425b84fa85432b0407985ab0a1a02ac08593db0256209c05d8bbd067a4ae4893812e852f17cc16540f18f76548cb52942681570a5c05582cb0afe14d41bc8ac081570a5c1a8812b015603c4150429786a204ac22482970af202ac1bb882f08650a5e22482970a26207c16543518b560d4418a857f05950d461a883150a690d46634831515820d44165453590420b2a085c10b1582144c2d5831505964f6c8a088330b8a1fcc16892271529042e08585ab062a0b2c28693db0be614d441684751092180c07185c52c7a2ef433482390d41180eb8182ca821715a418a82cb0a1a4f6c085882b024e2c443d0433982260e9c01186db067116ae2d585cf862a0b2a2d5c4490be60dda085c10b0a9a0b44921449198961244186459d881e0a322bfc74f158514d662785f3156d13ee62e85f31575125e09b848708bd124627d85350596125c11c8491152914d603f825e89f7114c095449788a604ac11c8a950f7a2eda248c36b0a325a0cb81882901c647b4bdf4453801e097a160c4810582034a210c23104990ed6118812a87130f641c34339878613f2197c5350a8e049a17fc00f02550b2e105842085630f041ff42a7826e117a07ac2a7067203d442342a7854e0c5455e42a7865e312a152c4ad051d08d623f813700c904d615886c304ed04ae1c48135054a0bfc11a81350aae48c4414860b02564c34165428d826e116a095c2ff071208d409a8557246220ac588850d0ace04ac5068c5527ba0a9c146412b8ace146425682ff071208d409a85572462209c05d812b0de61b4c2bb83b52b260a3439c811706ba599c22783070b56232440d8621107a114c07686db09f90bfe1c4812b00fe04d4152c2a505fd02e624880b8890f121c05c407380e602e2118c231017101d603a80b880db01b405c4495892e02e2245c4950171120624080b884a7122c05c40c7818e02e2068c0d10171032e06580b88187030c05c40cd819a02e2038c0710171092e12580b880d701ac05c40b1816202e2057c0af017102fe05f80b88183030405c41f184a602e201ac1f10069134e17a86ea85db0bb41264265865a13ea0f6c54103d9079e269848e82a7079c0a941838e760992016c183005915f62da88968a0b42541c94089960e0222280c3390a09136628084d8804f079c01345738aaa4b52290c11501290b463ab825e803f007c168415f8b6a057a02ac0550c0d0f361e6852087630f341d843b7879a0eda203c3cd0c690196203806487ff0ffc0324401880201921d5c3ab00c91216242806487db0fb403243a3874601921d3c3a700c912462488064890f121c03243f187e20192039c07300c90fa61f4806487cb0f9403243e387c601922b8c62900c915b6312806480eb01d4032456b8c2e019228fc60f00c90e961d280648a3b184c03243eb87d601921fec3fd00c9145e30f806487eb0fd403243fb87f601921f9c3f300c901b60368064897b145c03243c3878601921e0c3c100c911fe28f8064880752ec3b943218caa18da0ecc1d90cc90ae628e864a826b02e409a823507121ef411a83892d0620ac58882b91896227419e80e3063620f42b38bea85730e24625833d05710a9605c85f3026a08d2095c2a50af204aa152c389046a155c10582a5242648c414688290c1600dc98683210596159c43a883c8713082c1c443bf8cc20c241ae90c285c30e3c18e837116121fb457d82e1001e2be20c3c56b1c1103e60c38571031a12f2049c5490a96024c18340e181f203820bac62b00c9017e02f8174828319d40a042b98ada2eea150c8fb15860ae463440d381a602e212ec541024d0956150965e833b067434741f59b9a0f541ed8dca83e7401480083d71b9d07be201806503de07cc1df8ddc83e70f541ed8dda83df100c12a8064829707d41ec814b006e07bc0f98d8283eb09740fa87491cc10976268847f03e212ba12ad03d1bbe0f5c81c41e9806e095420180651b9a07a412e456ba16e0f6485845639f2205fc7e44429806e10a42b183d71f0e07a480045638e8600da214c429006d0c6e18d80368433086c10c96908ac33aac10a8ebc8abf)) (q (ReplayFast.packedGroup 6 0xb0421782090ca609aa13ec36302d9009632c80430ba61d540a1851b004a0edc38281670b5e04cc21781fb03ca194c1008143015e0824135c89907be3d8c8dc420982560044201946309bd081601b80d5840a003a012c0b90cb210743dd820103f6194c15680d509ca15dc279857500ca34546ab8cff032e44ec01240d58086174c3aa81430a360e8c2d7865904020ab406980ef01aa5cb43dd813322be0cd4100865303f610740bd8437026e4b8c01b80ab0eba458c344843f1e9e0d043c68cf104fa0b5c148820907320e7404380010f0e1e0c3c587d50f7e20440e784790b22206c13597a320b50ab603a87ba840b0c3c10242ab82d205ac08c866b09ea0ab426042a18462019214bc1f102550a0e390816c85030c2c0b1427fa08a383c0128e9684ab37bc126879d20e908ee1ae800e83e707cc12641f58502003a0f6c24d03e600341e7867703d907ce0fa81f282db0b7c055c16d0155088e2e5865e836b15b4242823482db05b442c419b82fe1cba0b1cbe309b2095a0a4c5450e7605542d641478292051c2da800f05be058c0b6c2db05b23f8a0b1c149028e16d4007885905bd0556339856b079a4fa206ec6df0b0d02de1e083e32b3d00462cf85950cbe04ac04484c30746037407580e3095a1074c1380110bc617a42f585ed09be4b8c10081f7016e42dc7498f9101ae401a05bc265049615dc3b090df055634ca008c0890986609c2cf85950cbe04ac1d180eb01c612b420e80110bc2177c2ee840725c608ec0bd80b708ee11b41328aeb099a5d0caa6800e816f3f2485c8d7509fa02dc07ec051232a034a05bd0411d26000407e87870522058a008c0890986167c2ca865f02560e8c21680dd01da12b400a80110e0a02dc26f81f7018a148205bd8270256179c05b81db02aa11dc2368223015e08920aad0bb059a35d412a827e816f609c2cf85950cbe04ac83d847720fe17f434d85f916aa092c8104011b04e04ac071801500220f2405b85e52976014427e86db03b641fc6f783db20f502de2cf8595002a17bc971819b0e0209940ed907a811303740768565095a16842cf8595002a10d498c8e0b2a9252c48fa853d081e1c1427484bd02aa05b4a1581b50506197c3468089016e080437e83bf0ccd02263b182970a524a7404482f503b634ca14bc06b0b050a0e32c86ab0212096a0dad42b2a92003414186590d5604240da42838256061c23b846d04472bac2668be52de633720b6c5a102da088c0b7915d0591055600a95490e0a011c2b280dd23ea12f47058435081e152ca58931901c6167c2ca841d0bc6177411d804f0cb206fc3088154809f08ec095865f080e1af40bd826520823f2474990b908ae013a132c47708da2bac2668cdf05e2337211dc6b5047503760768565095a16842cf8595002a508426284c70dea10d40859549296214f42a5870500a210e406e86db0506177435e8265068209a2141c4c72a920054076859f0aca10d429e85a128421c1421c86db095a1bd42628051054a017414186c10e490a0e0698793049509f623f806507fe06ac1d1882281bb005406e86db230d09e635985e30b0107a60f48429049909ce1e0806484bb0b5c3234253a056004c02d805704e6095415f423f8bba160211dc40728c623d4125422b8cc2003a0f6c2db001d075e1e1805100c904a618b800e822b15c409540f5acce003a059c253025502ae180800e81471acc2e08580801f02cc18a82cb001e154c1bb80e91469025609b84870801003e09483150596143408a80950156129455d80a306864aec46388271066019c3f981d718be003c07a812a83af0dd4b99822f047e02841da80d2815b14cc12e40a3815604540568bff0dee2aec4928315059602542b480a300ce11fc05c970301c60cbc093853f0d6e150419c40a3822a2aec18a80a3059504a618a82cb022a018c09480a3157504a618a82cb00c609f208ac055045603440eb8315059602ac14b81290a32159c04a817b0542045409381ed23ea10048a6823a83db159c0eb82a1022a049c07680ab012a05ec28c80f1025205140f6831505960a5c37b8015095a131c391851d07ca0a0c36d82792bda0abc362854f082e100c21884e084f302ac04a817b0a3203c4699411581560c5416582970dee005428c84ad012a05ec08a8113023a604ca929121075609e2150c22b01a2075c055831505960a5c37b8129002a14642b382a107560ac408a85af0db60f0c20f42b183ae159c0558519025208ac06882a1074602540bd80f1028a07b448942a1a3ea1c24126422b815602540bd851901e204a40a281d703da159c32380d301720c9a0f6c1f10462191c06941d7825202ac04a817b0a3203c4256806703ae04ac0f8800f08a60d8c6f48cf9055605c20ebc09500ce0c5416580ab0a32159c23b88ab0abe20aa094c0ab0a32159c8cf8063002a02540bd80f1062a032c16582210c865a7444c81ed024e038c2ab8b1281eb5a845db409581ea0c5416580950a2202ac059837701e64f6c413882d2e4a02ec424852f0dba545c094800f0256106c23b952881670c5405982ca812b173c055817508fe02548ee86c9076602b43de8aa0812b01d40a2824b015605d423f822b052e0b1c88a81c1038617440b58169012a2aec5db84a5067a312a04ac0150ace1b5c093811f098e1c140eb824d0832) (q (ReplayFast.packedGroup 6 0x7ec023803500a311b423b84cd04722f9200ec0130d6e15a421a840f000e02ac2a1811d296207242f2868d003a1d8a027c6cd03be03dc40d8b250d6205845a5401d803a088400380ab0ad2004c21a85430d6e0474a5881c9081e5554004865b2e7a1adc04486e30b0d011e1a59042806b42dc7e48e93200e3ba42fe87c70001004e00380ab001218f401282210752001c05580090026081a00ec0070156002432d9549082614fc09b80138a8a0142004c63d0012088caa44009924e042411040078ad204c408e8007024a096c0ad812d0211001e0988659000e0024aa4865b00e60072003c6530262196c003802503f600fc0098583004a04ac32d808f0ca604c4021808100d6034c385805b00ae022439694630039004e098803f01021c142c1972d1ece0552003c65b0262010c0ec801d000e004c2c085e125c602f4069803900f9004e040813103b2001c38282210256196c0478653023a010c2b4817b002618542d68efd1122457c05e80d30072008c7b380db02a9004e0408315026207640038705003a04ac32d8653075a038c021841d28c617542f085e325c602f4132847d1dd23a4c7c89041006a0a02003c221003a0c54095865b011e194c098811d01c6010c0408569083a001c0098047037e01ac06982c1052a016c02b81d328c6013c2ef94b13056130c0a441d38e5a1c2a0dfc01d010204ac32d8653011e04c402181bf080e1c2c256851901f906fe44c85df0c5d05562b48435081e150ca5883150256023c0988043010206fc2d181550b421b1ca3184e909ee01d4200415582aa169a0dfc8990c2a19cc0ba934107160f9a098c569024e14fc35b81170b9604c40e9802503b1042e23f810a806b021401a4073876e12b4028401d862a010c0df812b036202042b4808f0b82074c32981fd03f60ea4071811d00e60e541d383a3085a0fd41f880d30d960cd400e864702c6015c28387c880e7010c0df812b0b82074c32981fd0752023c0d880810ad210d4aa494b10a86193415a820900e6084206cc12b0e6e206cada407380da01cc1f583fd0046036c06c82b927d246841a0421181a6543419a846b01de12f4200420983fa15a421a864d0a86552402181bf025617040e98653075207ec04781b1010201d412f856b017a0a5444d83c30372100410884e90eda1b920fec043037e04ac2e081d3011e06c40408569083a088401287e1086a52c435e85430c0a5d4c01b843b04fd074e25a825a837f15c40df8131070a196202ac1d3001d014602081310256172c02883b70e160f4c00b81b1017a023c02180d304be07f2028c0250442010408e8131025610b42e580810ad20e8c2618059098e01540e98023055a082424983df07de023c02882a501a50ab61e380b108b501562638041010215a402c8025023a01548af97cb0b0d081e21685cb026f047402080ab002e52ec09b40ab892a07c409885690cb210d4464825a802f02e42b482af002e1adc21a9549296204742a1840f0392555401083c10bba0ffc126847f097a00e403a806d2b5a008c06d915b0b0d005e1d383a3002e12cc077832e802f18f41d283a3074e52ec05c80ab040e005c15682bf0d1a1a242ce80bf04e50afe1d194bb074e081c00b83a50b8602ac15785690e6a1d6431d8f670c890ac600784610692079a055c0ab040f153408b82d1040d02ae1f9847f006e0fc41d281e1004a10b41d183a7055e52ec05c85690b86005c15f80c503ee0ac42ce81e5065a0e4405584eb0dd10afea5d81e1004a18f411080d30c8e1f2417e90d50b0d081e15794bb01720e941d38569057e16bc2a6806d03c2009410380c50b3a1f041c885dd09d609ca15fd4bb074a0e8c1d381e1002e0ab401283a30ad20ac435c81d8856302e406280cb0b3a075c3ae868c855f02e4040957d018a1672156cf4f0bba1d740a385ba85430c5c01b427d85ae169c2dd86c504f90a0e141800e82af0a2477341198232055a148c6bb025509d628f812a80871aec021426b894211c4440425f80ea034a102c5cb0409094e69984c726dd091e12f8f82846335f42938b2681cf039c16a41df8c6629f2099c1df046202e40128132840b12b41e8832e83bf0344012842f0442172c321804d076200240208567107a077a0ebcf831d163b7c854875f1c05006e41e85cb0035072e32b83b0826f113c1db413381a2172c10940fb8b261b5c08f40b78bea074c269835d039501be8a882468087137c09540258ba6010c012804d0f760804037857107da04aca3f8205011f35d46ab86991af901be18a8201004a4f940a180430ba61d549958059009a12f43dd808f2b9245f458b863f016e04cc1e1806f01f609dc184800f06be05b2099c5af02ad02dea3f812b0ece137a047c0252656174c021804d097a1d543dd8133028602dc047956f0a3609d411881d6816f13cc03a82a0811f047401286510402050c02185d30eaa4cac02c804d097a1eec12982310086174c099814300ca09cc06983c3026e008c047854f0b7602da129c04d00e908162e98043009a4cac3aa87bb02664c2c2b895df22960474ad74059802603ac28d40258f7600940358059040210bc0694059804a09ac05688c302660c540fd80590c02081202cc059001e465438a825302d909ae012870b0746131c32c80130ba6010c3aa87bb0266050c08e824b00d6) (ReplayFast.packedGroup 6 0x666ca8ebb07b23afa008d30d07c100261ec8d8c8003002400080d1019a004405c803700321664217814a8033000424a80d1019a00dc00880b9003210bc4c481a48033262422640098002007c01f80c7019a00440eb800101a2007c32980350cb602040668011001206f40e182a30e7a0eb41af40098002034400f80cd0022002400c876510610026000803f0266033400880b909160024007801d062619ea004c00101a2007c32982210752038c0278035085604cc2b480cd00221254095848b090202e41ae82fb129a3ffc004847b01b23552027c001092a04ac24080b90916013a01ac00101a2007c3298221019a004424a812b090202e4245920d037a20c41d48051006a038c027c04f06bd00d600080d10022007c0668481044212549068831037a04cc063812b091602e4346867b00a20d7423081e7006a132c11c870e80a3000400880cd007e007c06381d6803f000402888c3003e06a41b7401f800204cc0668011092a04ac240801f017101460008133019a004405c81290cf500fe0008133019a004424084950172122c2318051007e0cb44c48661001e016c3788509227a003a02dc3330662016c54d401f8d1a007a02dc50902ed0146000813301a203340088481092a02e411086530cb6014402d8831007e0174158867a80bb000406880810c460cb4983403f8d1a00fa02dc081241a00fc19688a680a30cb404081bd241a229c01fc12b003f00dc21d8ffe803b123cbdd86b08027134c04f40118002031c0668145002215a424a898903ca004c093801d02b215a409384f1007e0794329842b0b8e050c0cb84ab06de060c251889b0df6007c36d85e100c2046200ec4f1007e26240a1813302b2065c00e803f0286036c890972d004613aca13401d801e0a140b640138002125400889890b8e02e408e8013047e16042d0854d002f045c88d82828027044c08b81ad006e093c16e4011800203440008221028a190c1d4848107de04cc24580b9083a03340638037002205ec028801d0342004c02d81a10b82020431183ad002e035202dc001092a04ac240843a803b00040a28133090208841f7817b00a2125401b85c1010202e40dc85e328c6228c00e40519f2e09842df90b2803b10ec09540178c2a05ec0dc871b0e2e0b1ca13870b25920e2c27e8d1b1a2a35f467f809b1a8100460008145019a00dc063848104420fbc2e080b9083a028c13c85d502e211f400e80171b46378c1148010803b3eac757821b0021005e00b8ec3042a004200bc41d0452026c0088e6a8027344c68c8cfd013634fa008c001092a122c23080d90811002617c929c800f07540074001802e002400381f1025608bc20e801d002217c4c0e8013062a0314065966100a2194c12581f70b0216942f1884d075a095c74b8eef1c1e3e5c8058fcf000205fc3e340578ac63822028c4b503f1004e003800f0026092c010c319006d004e0038011003a005c00481f1025608bc2c085e125c60c5401a80368023007400b800703e204ac1178569004200442a1853d0a9610b420788ed001a0c541258035002210b401080070a96150c00e81f10ad214f447681f70a9207b4100824b036603142088413002e00242d983090026140c18480db03da04d403b80510b4e1db43608def0f3a23f2028c5ef27321272009c56901121c1403b821d09d647d2008c021003a005c004800703e204ac1178569083a10d418a80c52cc20514329824b004a07dc0f2805102ce010408e83b7098600541888013046200542b48435098612b43e4805d09260042009c0130255014620e88c30027003c028846d08ee133457580132895014601a83a106b60dcc06b837e806b003c1898035099a0e3c3dc83c4806b155c2bd84468043032c003401d800e15a42e585cd0b82196c21a88c9019607a200bc007002e0e942e080cb0499005e18a8009000e07c42b4841d002e10d4a5885430a7a152c20888ed0196092c100824d0b7a00742188721028e096485182471f86066c701401d800e07c42b48315002e10d42a1854b0a7a23b412580cb049a16f40fb8201018a1044a5886b70012107416b85b3060e0c2435e81830682047c14d810b011256b484090771bde0074397858d02fe0a247d9401d9e8a3dbc0e88e9c802f10b400381f10ad2005c08b801d096a197c31f97e9020500762b4800703e200240d883a70746005c08b80c50196049c1ca841d0ca6092c01281f701c6007439c873b02c63a5c85c8eef1c1e3e5c024813d0f1e05fc85e94cf1f9d00769ec8308802f0a8400740138626003a004c00703e2005c0038009002603141124013800e07c42b48009081e10d42e5863d11d6092c11f82ad298607dc01283152976107445d811f09621cd48af80cb022e003c062812b01f200dc01a847706261ac2004c007062a00242ee8aac8013001c0658009000e07c4010812b083a004c70490b71d2617dc2fe81e1004a00040678f908027002400381f1025611b423b84cd0636194c12580250d162d2c2f480f88013001c0f880210256078410081f707220314065824b03e6061c0f580f9099611b410f8b22800f15a418a8007015604ac00986b7086a52c408e8543081e005c0e485dd001202fc0f78051030d002600986b70ad210d420780070156150c08e94b1039217a42ee8017062a0024095841d003a)))) (q (q (ReplayFast.packedGroup 6 0x2d401a829700b600f4069800f063a088c09583b9036a5432007c001052e034c2eb805b0dee020401085670a3206a4078811f033604f415280ed00c209cca4f804d01fa003a01ec00100b6040414b8081004203ec01e8e69009a1d542c1805900da015401140fb80c6016c17f80b5006a026407d82f3022203f601082970442015437b8703010212b42b3851903524194a9a813d0e0a1c5c0ea80fd1a2a34dc6bc82431a8103ee031805b020200d414b8021011202040a081a901f6018409e414185fe0264088c001063a24441a1850d118e064457a40fb8dee02042b3851920ca467c0cd80fb01d60154007816f004504060008035013202d403b82c700b604440388075009a01d4284831d020254d49ed86c92cb1044614b80af004a070a080c001063a01d4734824881e3146407840b5819a0ed4099831d03cd00d60a080210132022408881db076a118ca3b80cd006a009408080b5065a057c2e38404828300d4012811103b60a5c02d8529024a02bc01d915b00ea0c74124412580fa07a201ac11103b60a5c010808901020884080805b00aa15dc04781df0c4600d40928d3326de068cba584c501fa1c12088c2970e060bfc19d8341022205040b1816505220b142f4957282cb050414b80d30e060a4499b82c482830334063805103ad044617f83410676009408880cd018e05040b1c1d320e105061da82970d7e050436081932152058c6df948b1b35058e1ec8ed929163efa0a0cdef0bfe0f648354111804a0a5c17f83410676044405f9753028216540a883cb0d820d120a0c03b2ea60a5c179915b032a0d12088c26902b9040619d834120e102be1038def04aa0f5c1764099862a0264010803f015e040417f831d2d322bec395981b04262bbc0718524820300040578af915ca008401f8101024e159c264823c820300040578ae5004202642ae8af90a26038c368831d0ff22a6c8668afb066e02ac55540af815e0264b4c831d01e61ff2057c2ff000202bc0108099199e03cc0b28001011e15dc01f81770476024c8f4844f0b3502be00080992f665bcc5ef4099815e026418a80ff8002044432740af862a0e3a04cc31501320bfc14c409980420c5401f83c5052e0d540a0872b099a02cc04c856f10ee21ec58891c72d220284057849b0a4a038c069806301fd02be18a83c506aa1cac0a084cd01320a4c2b74099800202cc32786a900421b9c26a81010cd202bc24d809902c614dc22e80a12d22576c3d14099816603cc14b80e30132028405f969106a606d204cc0e30132475c24b40af8ace058c07580af01da505a057c4ad0aea02bc1474163807e049a080c4d501661cac010803f01e60a5c3a9896b10f61e5440991c72d220284986849b0ace049c04cc0e30202018c069402180020c543988163004202641c78ae506260cc42ae81bf161a1faa0dfc371071d0266b4191cd10da0c5c2ab93f680430a5c18a802102c602fc39895930f461f9418b8098822320bc16740998692044417181c50442083422a809882c7058c088821d022206fa010c3150042072c0b1ca9b043e08449f98162843f52dc1b341cb862a008408881cb043b0c5c1e283332c49072e0888021037f17cc9218211066604e2010c001062a06fc1128021071e2b9457c8331053d00863988317052e008410f808102220d24a7a8cc50f46099c3f282e3038a0874044805b03ce01f413a827d0395089618b82970042087c111c1e702b906fe18b82970042087c1118211037e0574284897882bb057410341bf844a1cc414b821f0a1a11444ae81be844b0844bdd421f8266009410f42239436088c1988c4a84474fcc1c9421f84ba034a10ec1e7040d0676000836d03fe1cac37686d1284e0b3c1c984bd2e4a4e42090c00104d5004e000819d27ca0482007c013001d072e16b82828037006c007412b839604aa05bc0b7001d086e155800e82530b5c09442158d2653620dac1b50255084e170812a842304ac16b84528127024c0074209877e003a103c421025507f6184800e83f31a4c18141f386d2003a0f8c4d3001d07b6246812a83d71a4c10941e98a7204aa0f3c2330255060e0c1800e83cb094400740c9819204aa0d1c1a30255029e34980a6838f071c00741e185ca04aa0efc12b0afa003a0ecc445001d0386070800e83ab10f409541d38a4604aa0e8c4a3001d07263498912837f0b5c29841b98cee003a0d8c6930f8106a6194800e834b227c09541a184e2003a08dc11b001d066e190800e82bf057c00741978c62003a0bfc6932e2105de095966d001d05b634996e482cf1824007416385ae14120b0c69317c5022e349808a82b71a4c8b141558d26560a0a5c6931175052616b94a2828f1a4c8a541438eda003a09ec893025504de34997b0826b216c00741318bb2003a096c2d72ef90496af9812a823f20f40074119801e1dbc09541178d2657a2089c69327dd042e2d8800e82131a4c58b410385ae193207bc6932b91036634995de81af16a400740d5a8f604aa067c58b001d02f62ad800e81734bbc00740ab960e003a051c5ad001d027e349920c81371cec007408f8e72003a044c651025501f6353812a80ef189c09540738c2204aa030c60d02550176349868a80b7195c09540518d6604aa027c305001d00fe08b800e806b0bd4007401f84de003a00ec26d001d) (q (ReplayFast.packedGroup 6 0x4560d8800e82270b0c00741118002120a085d70f001d042640e800e820b11ec007410182fe003a07fcc7b001d03f6007800102d903eea94800e81ef058400740f1a5ee003a045c08b001d03ae0ad800e81c34c5400740dd801e00040aa40d98296003a06bc00f0002051a06ac50f001d033e0008137001d03260078001022d02deb0c800e816b003c00081128167042400740b1800203dc00740af801e000406c40a9a4b6003a051c00f000252a204fd051001d027600087268137027c00740998d2e003a048c5fb001d0226336800e810300048b9800e80fb0004348407780021a0a039c0010cf101c6000865c80df0004327406d80021872035c469001d0186239800e80bb1a6c007405b8d2a003a02cc475001d015602e800e80a31a74007404f8bfa003a023c5f7001d011623b800e807b19bc007403b846e003a019c239001d00ae352800e80430004205401f89da33f46b883891aed00769e581fc803703fc1c7400f801e026400e802105fe006c1c1801f06c9006e000809900420a5c17f801d001e006c01580d3014200cc90e86912ace209c05d85012efd00ce0008297003600ac06980a100420bfc00e800f013219743519567104e02ec36a96908057000404c802105fe007400780b3076a00ac32e84d70d463ab433a83ae80570ed404c846328ee209c05d80b300420bfc00781050a565ff415b402180020a5c00d802101a6028400e800f013215e41b6802b07064ecc1c9402b8be604e4192956701e60d3c90c4023869e5dfa010c001076a02642bc846328ee20ac4128827101a02cc00e800f06da00ec5c08021072602a409c40218a1217ccb4d8382803f24cc1b3401d8002006c015800f013215e40108297003a009400f803d00660db4011820703f60492011c0252692008c2b3811f02b21272019c0010056009400780330131010600082f6807b00040158025001e026416a803382ba03c42848343257620a4305802326920bda011c001068611bc1ac837a803f00ac00e8025004200fc00d829701120204007809902a2008c0d682c7040e00cc01e809b003e013a01ec0010af20db42d3811903c200ec75687510be61d1201dc4e30be61542019c025007e15e4196823b03fe07ec0c1835728420672011c02b003a053c0a88021052e020401186ff016d008e015801d004200fc00d82970102053c0a881fb030604f410d80730381007600d8297004200ac007809900b601b401193e3007a070c03b801c8047008414b802b0112016c036801b0102003c04c802305aa00f4019814302e200eca68403d80021a0c24784592f2a559a01dc2d50bda0a7406b82a90e5a03242ed402380560a5c02d801b01020084163801d03ca06f40b580a2803b000401080990af20a5c015801d04420154040800f00360db401d802300a201cc0698041027a01140a180ed0dbd00eebe4816900a201f408a84711c12410485c809d1f91007601f80e1003a018200dc02b0076006c02382c7035600f2023c0010056016c00d807100ea013414b803b017e033400780990af2016401e836d035e06540238471216e3ba40c28fc880b300ac02d801b00e202640358021052e00ec036803f0102003c02c832d00de0e6c09e406f8306050c0d4801f03f61b242ed80e310a20d5c25f405980b60e6c05181970341006e031800f0132016401082970056016c01d801b0102159c08f819b007203ac02a81fb03e21b6c01e81a5115901b611d81de8037000401d802b00b6033403182970102003c04c802105aa0bcc110805500b2159c07e811f003601b4382405980b24bcc1bd405980020d0c463403b852e003c04c857900b200ec244943f0d820d1a01dc099001e0164015805b019a0a5c010806b00e201d401d805b068200fc040811b00de07ec0e880cf023d01be03981bb052100ee00085790a124f6c414860b009a0d0404081ab0442015401181a103b601bc06d81b32a4a035401d9349041d01be00085db02ce038c38280d50c36083a02cc2ff03b6000404c800f0af200ac17f836d00b201d4238805b00e201340bd80bf019a00ac007829720e6406c73a8ecd00de354a02cc0bf019a018c015800f01320a5c69c82d320f601648d5907f1f6a40840c28ece80b315542bc88c703d900ee0008679081619f405483bc806b000401a81730cf2102c33e80a91d5500d62aa92d3104e20349638383075e135c054856127f100ae14b80010055003e18d8297004200d405a800f0076034c020805901220b540d6831d0019024602c8529052e008401a80b5001e00ec0698041024a02ba02cc05b052e008401a80b5001e00ec06980410112020404c85790442015402c80af1ac635849f18091028604f40398275024241ea048c001007e1b7ca11810b2696159c9b7809101621c1202cc2d500b2045418e81dc80b30b540f281bd03aa028a020c00101020094110805b00aa010416a805902460f4400d8705022a5f2202cc001004a016c2e281f300fa0792020c025007e0374020950f00b10376000805b2d8607c4129403b817e003c05a8035052e00f401d975322ba065418e8262807b0a5c0408021007e088402a803d05aa01ac038802301c20764030c0eb01b900f601f803d007202b402cc5c5036609149b0403d80aa016c36d81f11a664dbc1dd86df01d622b2007c0010202) (ReplayFast.packedGroup 6 0x155c03992311052182c2318487004e0054014c577007e023c11d8093089e0102013c31500de01cc010c07d02160082011d5930041005642b8020800b082c00d800501c2001402c855d004e145409c4005802a5ecc1058005064a02ac19f80152ace209c07f8138800b082c35786ad002a01642ae8139069e559c41388290176202496b80230a5a043c08680a5084a109c01880050f0e051404b40278be6005601383670aba016400a8a9d004f009c1c980330619009e01380590aba3f8441588250a1600dc014866911e60d9418b969b039900a602c80370aba3f844168849005a051418b8028805b00ec048802a8053123c02c8009007e15747f0882d1092092c009802901aa044c007837b011215d4256856701fa0d9427480b8805320a44048827101a121c271840d007a02a4213839f1c1d009e2ae8059002b485c7f0400b816207dc1044003828a005c00a800b004e000c12580170016005406480d1018a039c36082d5006e139c28c847f009e011c18b80ab01b2098422f805b2ca603da001c00b002a005c1108003004f42fc15d82891f2900560058201002a410c2e6852901460bcc74a9009217a38340439135004d005600b800b0402173429480a701460bcc31c802d0052078c8238d55002a0a2c78a402981323a5c24c900b1c1e021c01387830f7e04a40e74015823a048c06b400b802e032405880cf0b82190c31f8037002a0c5c0fa81b90536430c13b80df001606b48ad401f890e069a00bc0af003e00bc0a285c90162028c0fb80810c7e19040569483002e113a00fc02f0e2e1c6404e8049005212cc25697f5003d0126a7c8d791ae613cc1c48cfe805305142e48028808702541c383c100a900a6040859f0e321c4401780290e2e010c12580e3019603e4068975d006e0c7417440438332017a017c717028a17240518043026600b42e480810162520cba5822d0ace047406b402d8232355a014c0792d4900962e48080803303f40589482802700240698e930026410400c82210006190c06790b6803338240128529200e021c01387870f061dc43df802d1f463f2485c9207030e0932004c0cd059a3a4c0a2800903ee080406090071f223ba4043802f012e1e0c3df8289233242ec85c85c90145002600480cd059a41ec00c90b70b8200a42948f91051242ec38b82d480531c4c1104019800608842e682f280130514066824b20f606ac0db8221216e000e0a2805d0006026400c85b903160034175804900963a4c74b81331d1e05343d687af10761f342c780291c923a2c04d81010bd208ec24395730011012e0a280190b72000c0c5800d05d6026402e849f06fe04cc268814d0f5a20ec2c784ef0136121c1ec80cd06f901260a280190b72000c0c5800d05d6012c02482e68097051429481f7024901260a280190b72000c0c5800d05d601740258e9102660122025c289003101260a280190b72000c0c5800d05d60a1c13d8e291cf239bc74680db029a04b43d78e890f9a00a61b582170481003600680cd028a003409980190a5207dc0638029024a01241ec84cf05123b8a024c00d028a07dc0638529024a0064025832a8053051400180990032062c0068133018e012429481f7090e026c014832b024a012e1448da0805316e492a80290f661dfc09b806900963852024c5f11b3e3b847758e1b07ee0fe2006c6430be2014c0248019028a07dc294805d0be201ec00681251c120a243c8407b8c8604ea029c019028a14a40fb805d017e129c09281568033190c00c813b000602640a2852900ba020c7c78e3b1f0a014c79c808500f63a82042c0bf0031014e29480532986067c7b74083819a00660a285290032020c0998db707b23e2a041c0190a52190c02e8e0907b204ec7c240198c8617c400c80498276093200cc003028a14a40fb8133090e031c00c809b1b7601246c88db11b0636a403dc0310fce45d2024c5f112b63a943ad87790ef620ec3c291750ab1006604c8f891b6a3a8c71f8031031e0e32001c1450a5207dc7b08145000607dc02e8e63003203346c34019828a07dc001805d1cc604cc73083d9031a524402480c71c2d000e0a2864303ee17c403d811500f616e4294814503ee17c40998083000616e42f883f9040620c46ea828704f60a246d28dd31bc2036c14e9186800705140fb807b0266021400c8003018e3aea00cc14503ee06340614003810a000c2f8814503ee01ec0998103018e0062081c14503ee5244061c0c71b29020e0418361044e12bc1fb820280f705140fb8529024a16e4294814503ee01742f880c3010a080c0bd804f0302161416a86c108fe01ec144827b1f520a74809407b889611941c0817d07d201ea061c14503ee017408182ef01860e02081c05d028a07dc08180cd1d79040e0a281f701860a2481f405d80ba040c0a281f70c8604ec81d4115827607ba081c3d50b6e017402d814503ee0acc73381450a52190c0fb85f1072a118c1ea824d00ba02040648103011602acab98fab1cd63d840c084230e5d040e06483d508c6052408a8103051904ee2e58080826f04ec10140b38b9602cc05181a680030004102404d80020132007c00f00020852095c0010761024e0008092824b003c00081f882430c8c007411b801e00040f540a7801e000405340e581ca003a08cc13f001d045e00780010391))) (q (ReplayFast.packedGroup 5 0x6241bd40098012033c002847f00021bcc01280108013003c002847f028a0004047857700b200fc2cb863d000e04c432080f503fa0cb42278009003e0cbc00d80232ace13e41e18827283202ec00a80d10402092c02b848f0e1e5a4200ac6f302366084008c0030e450026007800502ea17c402c9567104e20b405d884900560144004848f04321022004c00f2ace20a43058001011e00fc2bb8641089e00ec0084001801e051402c80050026008401380012a4a12fc9c5882d109200a401685970c7e001c0fe80090be20fec0ba802b08b208bc01d8015023614acc10952b0952054c3774009800a11fc0048016805b0094053808c8053003c02c8013004200140009525097e009c79690b1096e42ec012863d0c8242e40d381048003003c013814500b200fc00983950266000425f938b105202cc40485730a5500060a281330b9600042b38d7501ad009e010803f005214940134029801e008400280132a4a12fc99e8397132a0a2c25c4021801e00fc002801301c6048c01095670aea20a430580290976045c25f4029801e004c1b280e30aaa222c0318021002a0012010c00f002614ac1b29567104e203405b82b68037003c02c8063019602fc06680751a7200d200cc47f0085001600783150009004e007874d062a004c231806100b201ac00d86a9071e133423f80f3078a022407f835510ca157439587412e2a1b2443d91c7025e0284153828d011603ac20a88990b4e147438e4013802600b418a8009005e00a400a8020802700a418a802f08fe002400c8013099900b618a8009005e00a40858015003213fa014c315005200b401b8129001e0c540a28567023e03b4017855d0e56000c01886c90e8221944369205239a51dc1c7809f078900c628c85672a6a1c7c886804c805f0014007402d86f6126c09083e0805303a40078397062a12ec9768813071e03fc1e240278b9604aa011c06502660e1a00bc3872732005c97a402189c60066007872b0aba11fc20680e5021217c44038865084a1d041ca86c927320e1a00ac47f0027121c0598094801f000c34f8145001e01c4039831500de155c286923118aa20a4415860b16224f7402080e30ace047a007c315002a004c007857500de155c91888290c16051402081330ace044428c90652a6a047400c401380de155c918882b16220054022802100ce01dc0a2824b00250086288807301e6041a00ac07301e60c5403785570a1a48c44158b11002a018c0834015862a01bc2ab8073246220a43058111002a008c010803f00da15dc07a80290d0a08d4020862d0a2e071a011c06f0aae01cc91888270176008a00ac31500de) (q (ReplayFast.packedGroup 3 0xfc00280070aee01fc15e8567022d001e000801300070c5414c4001801e00fc00281450002023c3798009001a000c11d80f5017a08ac05a8131032e002c06d85290b82172ca9a870b01de00e400394c3106211bc9a48018800f04d40e14003800200143798009001a05140478007014e033c040800b000a172ca9a80c901c615e43858179069a0ba400195d6800f02c400481450002023c0038208801b023c0a2802501ba001c11d801c8013003c01f81270ace155400496ed105a2124000808f00b2001400a83e100220cb407d87330456003433480f0802300fc09385670012004400ad349001d004600785552dda) (ReplayFast.packedGroup 0 0x37063a0a840008013000a02ac00140058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36215 : (runProg 6 (evenMask 217) (s36215,get4 s36215 0) p36215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h70 h76 h78 h79 h80 h87 h90 h118 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s36215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,Z7613,(R u1 Z4 1)⟩,⟨(R u118 Z1134 118),(R Z4839 u8 8),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨Z2649,Z6858,Z2649,Z2649⟩⟩,⟨⟨(R Z193 u76 76),(R Z3918 u87 87),(R (R (R Z7767 u28 28) u64 64) u128 128),(R Z193 u76 76)⟩,⟨(R u26 Z1315 26),(R Z5207 u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2079,Z5767,Z2079,Z2079⟩,⟨Z2821,(R Z7004 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4401 u87 87),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1513,(R Z5311 u79 79),Z1513,Z1513⟩,⟨(R u43 Z2243 43),(R Z6034 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R (R Z7201 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z993,Z4680,Z993,Z993⟩,⟨Z1662,Z5464,Z1662,Z1662⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6713 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7460 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R (R Z7651 u28 28) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1161,(R Z4856 u8 8),Z1161,Z1161⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨Z2669,(R Z6905 u70 70),Z2669,Z2669⟩⟩,⟨⟨Z300,(R Z4032 u8 8),Z7798,Z300⟩,⟨Z1390,(R Z5247 u79 79),Z1390,Z1390⟩,⟨Z2096,Z5789,Z2096,Z2096⟩,⟨(R (R Z2864 u54 54) u64 64),Z7076,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4524,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5331 u87 87),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R Z2294 u76 76),(R (R Z6230 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3101 u128 128),(R Z7255 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1024,(R (R Z4772 u8 8) u79 79),Z1024,Z1024⟩,⟨Z1756,Z5507,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6746,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7503,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7677 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1222 u8 8),(R Z4875 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2018,Z5719,Z2018,Z2018⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6944 u70 70),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z385,(R Z4220 u79 79),Z385,Z385⟩,⟨Z1412,(R Z5265 u79 79),Z1412,Z1412⟩,⟨Z2195,Z5818,Z2195,Z2195⟩,⟨(R u113 Z2928 113),Z7115,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5381,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 (R Z3179 u54 54) 62) u64 64),Z7411,(R (R u62 (R Z3179 u54 54) 62) u64 64),(R (R u62 (R Z3179 u54 54) 62) u64 64)⟩⟩,⟨⟨Z1040,(R Z4790 u8 8),Z1040,Z1040⟩,⟨(R u107 Z1818 107),(R Z5542 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6801,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3519,Z7543,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R Z7735 u28 28),Z139⟩,⟨(R Z1251 u87 87),(R Z4894 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2048,Z5743,Z2048,Z2048⟩,⟨(R u118 Z2783 118),(R Z6975 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨Z1489,(R Z5284 u79 79),Z1489,Z1489⟩,⟨(R u43 Z2225 43),Z5854,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2996 u90 90),Z7155,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z957,Z4604,Z957,Z957⟩,⟨(R Z1620 u87 87),(R Z5426 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3258 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1095,(R Z4808 u8 8),Z1095,Z1095⟩,⟨Z1861,(R Z5562 u87 87),Z1861,Z1861⟩,⟨(R u113 Z2604 113),Z6827,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R (R Z7626 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1149,(R Z4843 u8 8),Z1149,Z1149⟩,⟨Z1889,Z5664,Z1889,Z1889⟩,⟨Z2653,(R (R Z6873 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3996 u8 8) u87 87),(R (R Z7775 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u26 Z1325 26),(R Z5212 u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2083,Z5771,Z2083,Z2083⟩,⟨(R Z2835 u87 87),(R Z7014 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4408 u87 87),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1517,Z5317,Z1517,Z1517⟩,⟨(R u43 Z2247 43),(R Z6054 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1001,Z4696,Z1001,Z1001⟩,⟨(R Z1673 u128 128),Z5468,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2490 49),(R Z6722 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3378,Z7471,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7657,(R u1 Z38 1)⟩,⟨Z1167,(R Z4861 u8 8),Z1167,Z1167⟩,⟨Z1970,Z5701,Z1970,Z1970⟩,⟨Z2673,(R Z6915 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z320,(R Z4046 u8 8),(R (R Z7811 u64 64) u128 128),Z320⟩,⟨Z1394,(R Z5252 u79 79),Z1394,Z1394⟩,⟨Z2101,Z5795,Z2101,Z2101⟩,⟨(R u118 Z2869 118),Z7087,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z746 u16 16),Z4534,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u78 Z1559 78),(R Z5339 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2301 45),Z6302,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R (R Z7271 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1028,(R (R Z4776 u8 8) u79 79),Z1028,Z1028⟩,⟨Z1771,(R Z5526 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6779,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7510,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R Z7688 u28 28),(R u1 Z89 1)⟩,⟨Z1238,(R Z4879 u8 8),Z1238,Z1238⟩,⟨Z2025,Z5724,Z2025,Z2025⟩,⟨(R u113 Z2720 113),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,(R Z4232 u79 79),Z389,Z389⟩,⟨Z1457,(R Z5270 u79 79),Z1457,Z1457⟩,⟨Z2202,Z5825,Z2202,Z2202⟩,⟨Z2946,(R Z7128 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4576,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,Z5394,Z1586,Z1586⟩,⟨(R u109 Z2325 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R Z3183 u54 54) 62),Z7416,(R u62 (R Z3183 u54 54) 62),(R u62 (R Z3183 u54 54) 62)⟩⟩,⟨⟨Z1063,(R Z4794 u8 8),Z1063,Z1063⟩,⟨(R u107 Z1830 107),(R Z5546 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6809,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3536,(R (R Z7556 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R (R (R Z7740 u28 28) u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u26 Z1255 26),(R Z4900 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2052,Z5751,Z2052,Z2052⟩,⟨Z2787,(R Z6980 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4329,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1496,(R Z5291 u79 79),Z1496,Z1496⟩,⟨(R u107 Z2229 107),Z5861,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R (R Z7162 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z970,Z4620,Z970,Z970⟩,⟨Z1625,Z5444,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6598 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3263,(R (R Z7443 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1100,(R (R Z4814 u8 8) u87 87),Z1100,Z1100⟩,⟨Z1870,(R Z5572 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z6840 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,Z7640,(R u65 Z24 65)⟩,⟨Z1153,(R Z4848 u8 8),Z1153,Z1153⟩,⟨(R u109 Z1924 109),Z5668,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,(R (R Z6883 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z237 65),(R Z4007 u8 8),(R (R Z7781 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1360,(R Z5221 u79 79),Z1360,Z1360⟩,⟨Z2088,Z5776,Z2088,Z2088⟩,⟨(R Z2839 u87 87),(R Z7025 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4480,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,Z5321,Z1521,Z1521⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6094 u70 70),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3082,Z7232,Z3082,Z3082⟩⟩,⟨⟨Z1016,Z4708,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5477,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6733,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3385,(R (R Z7478 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7662,(R u1 Z42 1)⟩,⟨Z1202,(R Z4865 u8 8),Z1202,Z1202⟩,⟨(R u118 Z1983 118),Z5709,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2677,(R Z6934 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z333,(R (R Z4198 u79 79) u87 87),(R (R Z7822 u64 64) u128 128),Z333⟩,⟨Z1399,(R Z5257 u79 79),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,Z7098,Z2876,Z2876⟩⟩,⟨⟨Z750,Z4542,Z750,Z750⟩,⟨Z1574,Z5363,Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z6332,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7292 u64 64) u128 128),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1032,(R (R Z4780 u8 8) u79 79),Z1032,Z1032⟩,⟨Z1778,(R Z5532 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6786,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,(R Z7526 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,Z7697,(R u65 Z116 65)⟩,⟨Z1242,(R Z4884 u8 8),Z1242,Z1242⟩,⟨Z2032,Z5731,Z2032,Z2032⟩,⟨(R u118 Z2764 118),(R Z6962 u70 70),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4240 u79 79),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5274 u79 79),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2211 43),Z5831,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7138,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z922,Z4580,Z922,Z922⟩,⟨Z1590,Z5403,Z1590,Z1590⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R Z3234 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1068,(R (R Z4799 u8 8) u87 87),Z1068,Z1068⟩,⟨Z1841,(R Z5551 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3550,(R (R Z7566 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z179,Z3880,(R (R (R Z7747 u28 28) u64 64) u128 128),Z179⟩,⟨Z1299,(R Z5196 u79 79),Z1299,Z1299⟩,⟨Z2060,Z5756,Z2060,Z2060⟩,⟨Z2801,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨Z1500,(R Z5299 u79 79),Z1500,Z1500⟩,⟨(R u107 Z2234 107),Z5870,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R (R Z7172 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4640,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5453,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6650 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,(R Z7448 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z1107,(R (R Z4818 u8 8) u87 87),Z1107,Z1107⟩,⟨Z1877,(R Z5577 u87 87),Z1877,Z1877⟩,⟨Z2628,Z6848,Z2628,Z2628⟩,⟨Z3618,Z7599,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R Z7644 u28 28),(R u65 Z28 65)⟩,⟨Z1157,(R Z4852 u8 8),Z1157,Z1157⟩,⟨(R u109 Z1936 109),Z5679,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2665,(R Z6893 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4016 u8 8),(R (R Z7790 u64 64) u128 128),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1385 u28 28),(R (R Z5226 u79 79) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2092,Z5782,Z2092,Z2092⟩,⟨Z2850,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z663 109),Z4496,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 Z1528 62),Z5326,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2271 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3094,Z7239,Z3094,Z3094⟩⟩,⟨⟨Z1020,Z4728,Z1020,Z1020⟩,⟨Z1743,Z5498,Z1743,Z1743⟩,⟨(R u113 Z2508 113),Z6739,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R (R Z7488 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,Z7668,(R u65 Z63 65)⟩,⟨Z1210,(R Z4870 u8 8),Z1210,Z1210⟩,⟨Z2006,Z5713,Z2006,Z2006⟩,⟨Z2681,(R Z6939 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4210 u79 79),(R (R Z7841 u64 64) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨Z1408,(R Z5261 u79 79),Z1408,Z1408⟩,⟨Z2176,Z5808,Z2176,Z2176⟩,⟨Z2885,Z7110,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R Z828 u76 76) u79 79) 80),Z4558,(R u80 (R (R Z828 u76 76) u79 79) 80),(R u80 (R (R Z828 u76 76) u79 79) 80)⟩,⟨Z1578,Z5374,Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6356,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),Z7405,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1036,(R (R Z4785 u8 8) u87 87),Z1036,Z1036⟩,⟨Z1782,(R Z5537 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7534,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R Z7722 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1247,(R Z4889 u8 8),Z1247,Z1247⟩,⟨Z2043,Z5738,Z2043,Z2043⟩,⟨(R u118 Z2776 118),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4254,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1467,(R Z5279 u79 79),Z1467,Z1467⟩,⟨(R u43 Z2221 43),Z5842,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2986,Z7145,Z2986,Z2986⟩⟩,⟨⟨(R Z933 u90 90),Z4592,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1602,Z5414,Z1602,Z1602⟩,⟨(R u45 Z2334 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3248,Z7427,Z3248,Z3248⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4804 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,(R Z5556 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7571,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3884,(R Z7754 u28 28),(R Z189 u76 76)⟩,⟨(R Z1305 u90 90),(R Z5200 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2071 u8 8),Z5761,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2815,(R (R Z6999 u28 28) u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z554 107),(R Z4382 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,(R Z5304 u79 79),Z1506,Z1506⟩,⟨(R u107 Z2239 107),Z6000,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R Z7192 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z988 u87 87),Z4656,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1654 80),Z5459,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2435,(R (R Z6688 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩,⟨⟨Z1126,(R (R Z4822 u8 8) u87 87),Z1126,Z1126⟩,⟨Z1881,(R Z5585 u87 87),Z1881,Z1881⟩,⟨Z2645,Z6853,Z2645,Z2645⟩,⟨Z3635,(R (R Z7604 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R (R Z7617 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u118 Z1136 118),(R Z4840 u8 8),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1886,Z5660,Z1886,Z1886⟩,⟨Z2650,(R (R Z6862 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z194,(R (R Z3982 u8 8) u79 79),(R (R (R Z7768 u28 28) u64 64) u128 128),Z194⟩,⟨(R u26 Z1316 26),(R (R Z5208 u79 79) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2080,Z5768,Z2080,Z2080⟩,⟨Z2827,(R Z7006 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4402 u87 87),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1514,(R Z5313 u87 87),Z1514,Z1514⟩,⟨(R u43 Z2244 43),(R Z6042 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,Z7215,Z3052,Z3052⟩⟩,⟨⟨Z995,Z4684,Z995,Z995⟩,⟨(R u80 Z1663 80),Z5465,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u80 Z2476 80),(R Z6716 u70 70),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3372,(R (R Z7467 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7653,(R u65 Z34 65)⟩,⟨Z1163,(R Z4858 u8 8),Z1163,Z1163⟩,⟨Z1956,Z5697,Z1956,Z1956⟩,⟨Z2670,(R (R Z6907 u28 28) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z315,(R Z4036 u8 8),(R (R Z7802 u64 64) u128 128),Z315⟩,⟨Z1391,(R Z5248 u79 79),Z1391,Z1391⟩,⟨Z2097,Z5791,Z2097,Z2097⟩,⟨(R Z2865 u64 64),Z7079,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4528,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1547,(R Z5333 u87 87),Z1547,Z1547⟩,⟨(R u45 Z2297 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3102,(R (R (R Z7256 u28 28) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z1025,(R (R Z4773 u8 8) u79 79),Z1025,Z1025⟩,⟨Z1768,(R Z5521 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7506,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R (R Z7681 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1223,(R Z4876 u8 8),Z1223,Z1223⟩,⟨Z2020,Z5720,Z2020,Z2020⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z386,(R Z4224 u79 79),Z386,Z386⟩,⟨Z1444,(R Z5267 u79 79),Z1444,Z1444⟩,⟨Z2196,Z5819,Z2196,Z2196⟩,⟨(R u113 Z2934 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4570,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5382,Z1583,Z1583⟩,⟨(R u109 Z2322 109),Z6404,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 (R Z3180 u54 54) 62) u64 64),Z7412,(R (R u62 (R Z3180 u54 54) 62) u64 64),(R (R u62 (R Z3180 u54 54) 62) u64 64)⟩⟩,⟨⟨Z1041,(R Z4791 u8 8),Z1041,Z1041⟩,⟨(R u107 Z1819 107),(R Z5543 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R (R Z7545 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7736 u28 28),Z141⟩,⟨(R Z1252 u87 87),(R Z4895 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2049,Z5744,Z2049,Z2049⟩,⟨(R (R u118 Z2784 118) u126 126),(R Z6976 u70 70),(R (R u118 Z2784 118) u126 126),(R (R u118 Z2784 118) u126 126)⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨Z1490,(R Z5286 u79 79),Z1490,Z1490⟩,⟨(R u107 Z2226 107),Z5856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7156,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z958,Z4608,Z958,Z958⟩,⟨(R (R Z1622 u79 79) u87 87),(R Z5428 u87 87),(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z6568 u28 28) u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3260 u128 128),(R Z7434 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1096,(R Z4809 u8 8),Z1096,Z1096⟩,⟨Z1864,(R Z5566 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R Z7587 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R (R Z7631 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1150,(R Z4844 u8 8),Z1150,Z1150⟩,⟨Z1890,Z5665,Z1890,Z1890⟩,⟨Z2654,Z6875,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z231 65),(R Z4004 u8 8),Z7776,(R u65 Z231 65)⟩,⟨(R u26 Z1326 26),(R Z5216 u79 79),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2085,Z5773,Z2085,Z2085⟩,⟨(R Z2836 u87 87),(R (R (R Z7015 u64 64) u70 70) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z618,(R Z4412 u87 87),Z618,Z618⟩,⟨Z1518,Z5318,Z1518,Z1518⟩,⟨(R u43 Z2248 43),(R Z6056 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3076 u28 28),Z7227,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1002,Z4698,Z1002,Z1002⟩,⟨Z1678,Z5469,Z1678,Z1678⟩,⟨(R u49 Z2491 49),(R Z6724 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3380,(R (R Z7473 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7658,(R u1 Z39 1)⟩,⟨Z1168,(R Z4862 u8 8),Z1168,Z1168⟩,⟨(R u118 Z1972 118),Z5702,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2674,(R (R (R Z6916 u64 64) u70 70) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z321 u8 8),(R Z4048 u8 8),(R (R Z7816 u64 64) u128 128),(R Z321 u8 8)⟩,⟨Z1395,(R Z5253 u79 79),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5797,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u118 Z2870 118),Z7089,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z747 u16 16),Z4536,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5353,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2309 45),Z6304,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7277 u64 64) u128 128),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z1029,(R (R Z4777 u8 8) u79 79),Z1029,Z1029⟩,⟨Z1772,(R Z5527 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6781,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7511 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7694 u28 28),(R u1 Z91 1)⟩,⟨Z1239,(R Z4880 u8 8),Z1239,Z1239⟩,⟨Z2026,Z5726,Z2026,Z2026⟩,⟨(R u113 Z2725 113),(R Z6959 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4234 u79 79),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5271 u79 79),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2203,Z5827,Z2203,Z2203⟩,⟨Z2949,(R Z7129 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R u26 Z894 26),Z4577,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1587,Z5398,Z1587,Z1587⟩,⟨(R u109 Z2326 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 (R Z3184 u54 54) 62) u64 64),Z7417,(R (R u62 (R Z3184 u54 54) 62) u64 64),(R (R u62 (R Z3184 u54 54) 62) u64 64)⟩⟩,⟨⟨Z1064,(R Z4795 u8 8),Z1064,Z1064⟩,⟨Z1833,(R Z5547 u87 87),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6811,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3545,Z7558,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z173,Z3876,(R Z7741 u28 28),Z173⟩,⟨Z1280,(R Z4902 u8 8),Z1280,Z1280⟩,⟨Z2054,Z5753,Z2054,Z2054⟩,⟨Z2795,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z4330,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1497,(R Z5293 u79 79),Z1497,Z1497⟩,⟨(R u107 Z2230 107),Z5863,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),Z7164,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z971,Z4624,Z971,Z971⟩,⟨Z1627,Z5448,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,(R Z7444 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z1101,(R (R Z4815 u8 8) u87 87),Z1101,Z1101⟩,⟨Z1873,(R Z5573 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z6842 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,(R Z7595 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7641,(R u65 Z25 65)⟩,⟨Z1154,(R Z4849 u8 8),Z1154,Z1154⟩,⟨(R u109 Z1925 109),Z5669,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,(R Z6886 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z239 65),(R Z4008 u8 8),Z7782,(R u65 Z239 65)⟩,⟨(R Z1381 u28 28),(R (R Z5223 u79 79) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2089,Z5778,Z2089,Z2089⟩,⟨Z2840,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4484,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),Z5322,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3087,Z7236,Z3087,Z3087⟩⟩,⟨⟨Z1017,Z4712,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5487,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z6734,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,Z7480,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,Z7664,(R u1 Z43 1)⟩,⟨Z1203,(R Z4867 u8 8),Z1203,Z1203⟩,⟨(R u118 Z1986 118),Z5710,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2678,(R Z6935 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4200 u79 79) u87 87),(R (R Z7831 u64 64) u128 128),(R (R Z347 u79 79) u87 87)⟩,⟨Z1403,(R Z5258 u79 79),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u118 Z2878 118),Z7099,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4544,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1575,Z5368,Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z6342,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3121 45),Z7399,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1033,(R (R Z4781 u8 8) u79 79),Z1033,Z1033⟩,⟨Z1779,(R Z5533 u87 87),Z1779,Z1779⟩,⟨Z2522,Z6788,Z2522,Z2522⟩,⟨Z3495,(R Z7529 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,Z7703,(R u65 Z117 65)⟩,⟨Z1243,(R Z4885 u8 8),Z1243,Z1243⟩,⟨Z2034,Z5733,Z2034,Z2034⟩,⟨(R u118 Z2770 118),(R Z6964 u70 70),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4244 u79 79),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1464 u76 76),(R Z5276 u79 79),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2212 43),Z5836,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2962 26),Z7139,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z930 u90 90),Z4586,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,Z5408,Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6476,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),Z7423,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1076,(R Z4801 u8 8),Z1076,Z1076⟩,⟨Z1847,(R Z5552 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6818,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3551,Z7567,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z180,Z3881,(R Z7748 u28 28),Z180⟩,⟨(R Z1301 u90 90),(R Z5197 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,Z5757,Z2061,Z2061⟩,⟨Z2804,(R (R Z6992 u28 28) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4376 u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1501,(R Z5300 u79 79),Z1501,Z1501⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7189,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4648,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5454,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6652 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3325,(R Z7450 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z1109,(R (R Z4819 u8 8) u87 87),Z1109,Z1109⟩,⟨Z1878,(R Z5578 u87 87),Z1878,Z1878⟩,⟨Z2633,Z6849,Z2633,Z2633⟩,⟨Z3619,Z7600,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7646 u28 28),(R u65 Z29 65)⟩,⟨Z1158,(R Z4853 u8 8),Z1158,Z1158⟩,⟨Z1939,Z5682,Z1939,Z1939⟩,⟨Z2666,(R Z6898 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4020 u8 8),(R (R Z7795 u64 64) u128 128),(R (R Z271 u8 8) u14 14)⟩,⟨Z1387,(R (R Z5230 u79 79) u87 87),Z1387,Z1387⟩,⟨Z2093,Z5783,Z2093,Z2093⟩,⟨Z2859,Z7069,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z664 109),Z4514,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u26 Z1530 26),(R Z5328 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2273 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3098,Z7246,Z3098,Z3098⟩⟩,⟨⟨Z1021,(R (R Z4768 u8 8) u79 79),Z1021,Z1021⟩,⟨Z1753,Z5499,Z1753,Z1753⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,Z7492,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R (R Z7672 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1212,(R Z4871 u8 8),Z1212,Z1212⟩,⟨Z2012,Z5714,Z2012,Z2012⟩,⟨(R u49 Z2694 49),(R Z6940 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4212 u79 79),(R (R Z7842 u64 64) u128 128),(R (R Z351 u79 79) u87 87)⟩,⟨Z1409,(R Z5262 u79 79),Z1409,Z1409⟩,⟨Z2177,Z5810,Z2177,Z2177⟩,⟨(R Z2891 u128 128),Z7111,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4560,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,Z5375,Z1579,Z1579⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),Z7406,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1037,(R Z4787 u8 8),Z1037,Z1037⟩,⟨Z1784,(R Z5538 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z7536,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R (R Z7732 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1248 u87 87),(R Z4890 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2044,Z5739,Z2044,Z2044⟩,⟨(R u118 Z2779 118),(R Z6971 u70 70),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4256,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1468,(R Z5280 u79 79),Z1468,Z1468⟩,⟨(R u43 Z2222 43),Z5843,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2993 u126 126),Z7147,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4596,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1605,(R Z5420 u87 87),Z1605,Z1605⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6540 u28 28),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3250,Z7428,Z3250,Z3250⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4805 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,(R Z5558 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7573,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z190,Z3885,(R (R (R Z7758 u28 28) u64 64) u128 128),Z190⟩,⟨(R u26 Z1312 26),(R Z5202 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2076,Z5762,Z2076,Z2076⟩,⟨Z2816,(R (R (R (R Z7000 u28 28) u64 64) u70 70) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z558 107),(R Z4384 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,(R Z5306 u79 79),Z1507,Z1507⟩,⟨(R u107 Z2240 107),Z6012,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7193,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨Z1656,Z5460,Z1656,Z1656⟩,⟨(R Z2456 u64 64),(R (R Z6706 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3352,Z7455,Z3352,Z3352⟩⟩,⟨⟨(R u118 Z1128 118),(R (R Z4823 u8 8) u87 87),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1882,Z5653,Z1882,Z1882⟩,⟨Z2646,(R (R Z6855 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3639,Z7609,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3660,Z7618,(R u1 Z18 1)⟩,⟨(R u118 Z1139 118),(R Z4841 u8 8),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1887,Z5662,Z1887,Z1887⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3984 u8 8) u79 79),Z7769,(R u1 Z195 1)⟩,⟨(R u26 Z1317 26),(R Z5210 u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2081,Z5769,Z2081,Z2081⟩,⟨Z2830,(R Z7007 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4403 u87 87),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1515,Z5315,Z1515,Z1515⟩,⟨(R u43 Z2245 43),(R Z6044 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),(R Z7217 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z996,Z4690,Z996,Z996⟩,⟨(R u80 Z1665 80),Z5466,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u80 Z2479 80),(R Z6718 u70 70),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3373,Z7468,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7654,(R u1 Z36 1)⟩,⟨Z1164,(R Z4859 u8 8),Z1164,Z1164⟩,⟨(R Z1964 u54 54),Z5698,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2671,(R Z6908 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z317,(R Z4038 u8 8),Z7803,Z317⟩,⟨Z1392,(R Z5249 u79 79),Z1392,Z1392⟩,⟨Z2098,Z5792,Z2098,Z2098⟩,⟨(R (R Z2866 u54 54) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4530,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u78 Z1548 78),(R Z5335 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2299 45),Z6296,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3103 u128 128),Z7263,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1026,(R (R Z4774 u8 8) u79 79),Z1026,Z1026⟩,⟨Z1769,(R Z5522 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6752,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7507,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3825,(R (R Z7686 u64 64) u128 128),(R Z87 u70 70)⟩,⟨(R Z1224 u8 8),(R Z4877 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2021,Z5721,Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R (R Z6949 u28 28) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4228 u79 79),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1446,(R Z5268 u79 79),Z1446,Z1446⟩,⟨Z2197,Z5823,Z2197,Z2197⟩,⟨(R u113 Z2937 113),Z7121,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5386,Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6414,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7413 u28 28),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z1042,(R Z4792 u8 8),Z1042,Z1042⟩,⟨(R u107 Z1827 107),(R Z5544 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,(R (R Z7551 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3873,(R Z7738 u28 28),(R u12 Z156 12)⟩,⟨Z1253,(R Z4897 u8 8),Z1253,Z1253⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,⟨(R (R u118 Z2785 118) u126 126),(R Z6977 u70 70),(R (R u118 Z2785 118) u126 126),(R (R u118 Z2785 118) u126 126)⟩⟩,⟨⟨(R u12 Z463 12),Z4326,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1493,(R Z5287 u79 79),Z1493,Z1493⟩,⟨(R u107 Z2227 107),Z5857,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7157 u64 64) u128 128),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z959,Z4610,Z959,Z959⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5430 u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 Z2360 109),Z6590,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3261 u128 128),Z7435,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1097,(R Z4810 u8 8),Z1097,Z1097⟩,⟨Z1866,(R Z5567 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2612 113),(R Z6829 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R Z7588 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R (R Z7632 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1151,(R Z4845 u8 8),Z1151,Z1151⟩,⟨(R u45 Z1892 45),Z5666,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z6877 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z232 65),(R Z4005 u8 8),Z7777,(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),(R Z5217 u79 79),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2086,Z5774,Z2086,Z2086⟩,⟨(R Z2837 u87 87),(R Z7020 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4420 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1519,Z5319,Z1519,Z1519⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6058 u70 70),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7228 u28 28),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1005,Z4700,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5470,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R (R Z7659 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1173,(R Z4863 u8 8),Z1173,Z1173⟩,⟨(R u118 Z1975 118),Z5706,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2675,(R Z6932 u70 70),Z2675,Z2675⟩⟩,⟨⟨(R Z323 u8 8),(R Z4192 u79 79),(R (R Z7817 u64 64) u128 128),(R Z323 u8 8)⟩,⟨Z1397,(R Z5254 u79 79),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5798,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,Z7092,Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),Z4538,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,Z5358,Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6306,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7282 u64 64) u128 128),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z1030,(R (R Z4778 u8 8) u79 79),Z1030,Z1030⟩,⟨Z1774,(R Z5529 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6783 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R Z7522 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R Z7695 u28 28),(R u1 Z100 1)⟩,⟨Z1240,(R Z4882 u8 8),Z1240,Z1240⟩,⟨Z2028,Z5727,Z2028,Z2028⟩,⟨(R u113 Z2726 113),(R Z6960 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4236 u79 79),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1461 u90 90),(R Z5272 u79 79),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨(R u26 Z2956 26),(R Z7131 u28 28),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z906,Z4578,Z906,Z906⟩,⟨Z1588,Z5399,Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6458,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,Z7418,Z3211,Z3211⟩⟩,⟨⟨Z1065,(R Z4796 u8 8),Z1065,Z1065⟩,⟨Z1837,(R Z5548 u87 87),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6812,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3546,(R (R Z7560 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z174,Z3878,(R Z7743 u28 28),Z174⟩,⟨Z1292,(R Z5193 u79 79),Z1292,Z1292⟩,⟨Z2055,Z5754,Z2055,Z2055⟩,⟨Z2796,(R (R Z6982 u28 28) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u78 Z503 78),Z4331,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1498,(R Z5294 u79 79),Z1498,Z1498⟩,⟨(R u107 Z2232 107),Z5865,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),(R (R Z7166 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z972,Z4632,Z972,Z972⟩,⟨(R (R Z1646 u16 16) u28 28),Z5449,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6612,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3319,(R Z7445 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z1103,(R (R Z4816 u8 8) u87 87),Z1103,Z1103⟩,⟨Z1875,(R Z5574 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6843 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,(R (R (R Z7596 u28 28) u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7642 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1155,(R Z4850 u8 8),Z1155,Z1155⟩,⟨(R u109 Z1930 109),Z5671,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R Z6887 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z244 u70 70),(R Z4010 u8 8),Z7784,(R Z244 u70 70)⟩,⟨(R Z1382 u28 28),(R (R Z5224 u79 79) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2090,Z5779,Z2090,Z2090⟩,⟨Z2846,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4492,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1524 26),Z5323,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2269 107),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3092,(R (R Z7237 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z1018,Z4720,Z1018,Z1018⟩,⟨Z1731,Z5489,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6736,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R (R Z7482 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R (R Z7666 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1206,(R Z4868 u8 8),Z1206,Z1206⟩,⟨(R Z1991 u70 70),Z5711,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2679,(R (R Z6936 u28 28) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R Z348 u79 79),(R Z4206 u79 79),(R (R Z7832 u64 64) u128 128),(R Z348 u79 79)⟩,⟨Z1404,(R Z5259 u79 79),Z1404,Z1404⟩,⟨Z2155,Z5803,Z2155,Z2155⟩,⟨(R u118 Z2879 118),Z7104,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4550,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1576,Z5372,Z1576,Z1576⟩,⟨(R u109 Z2314 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R Z7401 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1034,(R (R Z4783 u8 8) u79 79),Z1034,Z1034⟩,⟨Z1780,(R Z5534 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6790,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R (R (R Z7530 u28 28) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R (R Z7704 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1245,(R Z4886 u8 8),Z1245,Z1245⟩,⟨Z2035,Z5734,Z2035,Z2035⟩,⟨(R u118 Z2772 118),(R Z6966 u70 70),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z406,(R Z4250 u79 79),Z406,Z406⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5277 u79 79),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2213 43),Z5838,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7142,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z931 u90 90),Z4588,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1592,Z5409,Z1592,Z1592⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),(R Z7424 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1077,(R Z4802 u8 8),Z1077,Z1077⟩,⟨Z1849,(R Z5554 u87 87),Z1849,Z1849⟩,⟨Z2575,(R Z6819 u28 28),Z2575,Z2575⟩,⟨Z3557,(R Z7568 u28 28),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z186,Z3882,(R Z7749 u28 28),Z186⟩,⟨(R Z1302 u90 90),(R Z5198 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2063,Z5758,Z2063,Z2063⟩,⟨Z2807,(R (R Z6995 u28 28) u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4378 u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1503,(R Z5302 u79 79),Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z5984,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),Z7190,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4652,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5457,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3328,(R Z7451 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z1112,(R (R Z4820 u8 8) u87 87),Z1112,Z1112⟩,⟨Z1879,(R Z5580 u87 87),Z1879,Z1879⟩,⟨Z2639,Z6850,Z2639,Z2639⟩,⟨Z3620,Z7602,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7647 u28 28),(R u65 Z30 65)⟩,⟨Z1159,(R Z4854 u8 8),Z1159,Z1159⟩,⟨Z1943,Z5693,Z1943,Z1943⟩,⟨Z2667,(R Z6902 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R Z272 u14 14),(R Z4024 u8 8),(R (R Z7796 u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1388,(R (R Z5232 u79 79) u87 87),Z1388,Z1388⟩,⟨Z2094,Z5785,Z2094,Z2094⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z7072 u28 28),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4516,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5329 u87 87),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u107 Z2274 107),Z6174,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3099 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1022,(R (R Z4769 u8 8) u79 79),Z1022,Z1022⟩,⟨Z1754,Z5500,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6743,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R (R Z7500 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7673,(R u65 Z65 65)⟩,⟨Z1216,(R Z4872 u8 8),Z1216,Z1216⟩,⟨Z2015,Z5716,Z2015,Z2015⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6941 u70 70),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4214 u79 79),(R (R Z7847 u64 64) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨Z1410,(R Z5263 u79 79),Z1410,Z1410⟩,⟨Z2178,Z5815,Z2178,Z2178⟩,⟨(R u113 Z2921 113),Z7112,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4564,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,Z5376,Z1580,Z1580⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3151 109),Z7408,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1038,(R Z4788 u8 8),Z1038,Z1038⟩,⟨(R u43 Z1789 43),(R Z5539 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6797,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,(R (R Z7538 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7733 u28 28),(R u65 Z128 65)⟩,⟨(R Z1249 u87 87),(R Z4891 u8 8),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2046,Z5740,Z2046,Z2046⟩,⟨(R (R u118 Z2781 118) u126 126),(R (R Z6972 u28 28) u70 70),(R (R u118 Z2781 118) u126 126),(R (R u118 Z2781 118) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4280,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z5281 u79 79),Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z5844,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7149,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨Z1611,(R Z5421 u87 87),Z1611,Z1611⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6563 u28 28),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3252,Z7429,Z3252,Z3252⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4806 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R Z5560 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z7576,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3886,(R Z7760 u28 28),(R Z191 u76 76)⟩,⟨(R u26 Z1313 26),(R Z5203 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2077,Z5763,Z2077,Z2077⟩,⟨Z2818,(R Z7002 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4388 u87 87),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1509,(R Z5307 u79 79),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z7195,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z990,Z4674,Z990,Z990⟩,⟨(R u80 Z1657 80),Z5461,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R Z2457 u16 16),(R (R Z6708 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩,⟨⟨(R u118 Z1130 118),(R (R Z4825 u8 8) u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1883,Z5654,Z1883,Z1883⟩,⟨Z2647,Z6856,Z2647,Z2647⟩,⟨Z3641,(R (R Z7611 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7622 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1142 u70 70),(R Z4842 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1888,Z5663,Z1888,Z1888⟩,⟨Z2652,(R (R Z6868 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),(R Z3992 u8 8),Z7771,(R u1 Z200 1)⟩,⟨(R u26 Z1324 26),(R Z5211 u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2082,Z5770,Z2082,Z2082⟩,⟨Z2834,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4404 u87 87),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1516,Z5316,Z1516,Z1516⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6052 u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7218,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z999,Z4692,Z999,Z999⟩,⟨(R u80 Z1668 80),Z5467,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R Z2482 u128 128),(R Z6719 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3375,Z7469,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7655,(R u1 Z37 1)⟩,⟨Z1165,(R Z4860 u8 8),Z1165,Z1165⟩,⟨(R Z1967 u54 54),Z5699,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2672,(R Z6910 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z318,(R Z4040 u8 8),(R (R Z7807 u64 64) u128 128),Z318⟩,⟨Z1393,(R Z5250 u79 79),Z1393,Z1393⟩,⟨Z2099,Z5793,Z2099,Z2099⟩,⟨(R u118 Z2867 118),Z7086,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4532,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1553 78),(R Z5336 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2300 45),Z6300,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3104 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1027,(R (R Z4775 u8 8) u79 79),Z1027,Z1027⟩,⟨Z1770,(R Z5523 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7509,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R (R Z7687 u64 64) u128 128),Z88⟩,⟨(R Z1227 u8 8),(R Z4878 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2022,Z5722,Z2022,Z2022⟩,⟨(R u113 Z2719 113),(R Z6950 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4230 u79 79),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1448,(R Z5269 u79 79),Z1448,Z1448⟩,⟨Z2201,Z5824,Z2201,Z2201⟩,⟨Z2942,Z7125,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5392,Z1585,Z1585⟩,⟨(R u109 Z2324 109),Z6420,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 (R Z3182 u54 54) 62) u64 64),Z7414,(R (R u62 (R Z3182 u54 54) 62) u64 64),(R (R u62 (R Z3182 u54 54) 62) u64 64)⟩⟩,⟨⟨Z1044,(R Z4793 u8 8),Z1044,Z1044⟩,⟨(R u107 Z1828 107),(R Z5545 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6806,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3525,Z7552,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R Z7739 u28 28),(R u12 Z161 12)⟩,⟨Z1254,(R Z4898 u8 8),Z1254,Z1254⟩,⟨Z2051,Z5749,Z2051,Z2051⟩,⟨(R (R u118 Z2786 118) u126 126),(R Z6979 u70 70),(R (R u118 Z2786 118) u126 126),(R (R u118 Z2786 118) u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4328,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1494,(R Z5289 u79 79),Z1494,Z1494⟩,⟨(R u107 Z2228 107),Z5859,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7161,Z2999,Z2999⟩⟩,⟨⟨Z960,Z4612,Z960,Z960⟩,⟨(R (R Z1624 u79 79) u87 87),Z5443,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6597 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3262 u128 128),Z7442,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1098,(R Z4812 u8 8),Z1098,Z1098⟩,⟨Z1869,(R Z5569 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6839 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨Z1152,(R Z4846 u8 8),Z1152,Z1152⟩,⟨(R u109 Z1918 109),Z5667,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R (R Z6882 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),(R Z4006 u8 8),Z7779,(R u65 Z233 65)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z5219 u79 79),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2087,Z5775,Z2087,Z2087⟩,⟨(R Z2838 u87 87),(R (R (R Z7021 u64 64) u70 70) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4474,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1520 26),Z5320,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2250 43),(R Z6072 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7229,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1008,Z4706,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5472,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2497 49),Z6731,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3384,Z7476,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7660,(R u1 Z41 1)⟩,⟨Z1201,(R Z4864 u8 8),Z1201,Z1201⟩,⟨(R u118 Z1981 118),Z5708,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2676,(R Z6933 u70 70),Z2676,Z2676⟩⟩,⟨⟨Z330,(R Z4196 u79 79),Z7821,Z330⟩,⟨Z1398,(R Z5255 u79 79),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5799,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R (R Z7094 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z749 u16 16),Z4540,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,Z5362,Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z6320,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7286 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z1031,(R (R Z4779 u8 8) u79 79),Z1031,Z1031⟩,⟨Z1775,(R Z5531 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6784,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R Z7523 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1241,(R Z4883 u8 8),Z1241,Z1241⟩,⟨Z2029,Z5729,Z2029,Z2029⟩,⟨(R u118 Z2763 118),(R (R Z6961 u28 28) u70 70),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z398,(R Z4238 u79 79),Z398,Z398⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5273 u79 79),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2206,Z5829,Z2206,Z2206⟩,⟨(R u62 Z2958 62),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z921,Z4579,Z921,Z921⟩,⟨Z1589,Z5402,Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z6460,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),Z7421,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1067,(R Z4798 u8 8),Z1067,Z1067⟩,⟨Z1840,(R Z5550 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,(R (R Z7565 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z177,Z3879,(R Z7746 u28 28),Z177⟩,⟨Z1293,(R (R Z5194 u79 79) u87 87),Z1293,Z1293⟩,⟨Z2057,Z5755,Z2057,Z2057⟩,⟨Z2797,(R Z6990 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4332,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1499,(R Z5298 u79 79),Z1499,Z1499⟩,⟨(R u107 Z2233 107),Z5867,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R (R Z7171 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z982,Z4636,Z982,Z982⟩,⟨(R (R Z1647 u28 28) u64 64),Z5451,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R Z7447 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z1106,(R (R Z4817 u8 8) u87 87),Z1106,Z1106⟩,⟨Z1876,(R Z5576 u87 87),Z1876,Z1876⟩,⟨Z2626,(R (R (R Z6847 u28 28) u64 64) u128 128),Z2626,Z2626⟩,⟨Z3617,Z7598,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7643 u28 28),(R u65 Z27 65)⟩,⟨Z1156,(R Z4851 u8 8),Z1156,Z1156⟩,⟨(R u109 Z1931 109),Z5672,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R Z6889 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4012 u8 8),(R (R Z7786 u64 64) u128 128),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1383 u28 28),(R (R Z5225 u79 79) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2091,Z5780,Z2091,Z2091⟩,⟨Z2847,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4494,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5324,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u107 Z2270 107),Z6140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3093,(R Z7238 u28 28),Z3093,Z3093⟩⟩,⟨⟨Z1019,Z4726,Z1019,Z1019⟩,⟨Z1742,Z5494,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z6737,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R (R Z7487 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,Z7667,(R u1 Z45 1)⟩,⟨Z1208,(R Z4869 u8 8),Z1208,Z1208⟩,⟨Z1996,Z5712,Z1996,Z1996⟩,⟨Z2680,(R Z6937 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R Z349 u87 87),(R Z4208 u79 79),(R (R Z7836 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1407,(R Z5260 u79 79),Z1407,Z1407⟩,⟨Z2175,Z5804,Z2175,Z2175⟩,⟨(R u118 Z2882 118),Z7109,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4556,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1577,Z5373,Z1577,Z1577⟩,⟨(R u109 Z2315 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),Z7402,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1035,(R Z4784 u8 8),Z1035,Z1035⟩,⟨Z1781,(R Z5536 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7531,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R (R Z7711 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1246,(R Z4888 u8 8),Z1246,Z1246⟩,⟨Z2038,Z5735,Z2038,Z2038⟩,⟨(R u118 Z2773 118),(R Z6969 u70 70),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4252 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,(R Z5278 u79 79),Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z5839,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2975,(R (R Z7144 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z932,Z4590,Z932,Z932⟩,⟨Z1599,Z5411,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6492 u64 64) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3237,Z7425,Z3237,Z3237⟩⟩,⟨⟨Z1078,(R Z4803 u8 8),Z1078,Z1078⟩,⟨Z1850,(R Z5555 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6820,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3564,Z7569,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3883,(R (R (R Z7753 u28 28) u64 64) u128 128),(R Z188 u76 76)⟩,⟨(R Z1304 u90 90),(R Z5199 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,Z5760,Z2066,Z2066⟩,⟨Z2809,(R (R Z6996 u28 28) u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u43 Z531 43),(R Z4380 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1505,(R Z5303 u79 79),Z1505,Z1505⟩,⟨(R u107 Z2238 107),Z5994,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),Z7191,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z986,Z4654,Z986,Z986⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5458,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6686 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,(R (R (R Z7452 u28 28) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u118 Z1125 118),(R (R Z4821 u8 8) u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1880,(R Z5583 u87 87),Z1880,Z1880⟩,⟨Z2640,Z6851,Z2640,Z2640⟩,⟨Z3633,Z7603,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R Z7650 u28 28),(R u65 Z31 65)⟩,⟨Z1160,(R Z4855 u8 8),Z1160,Z1160⟩,⟨Z1944,Z5694,Z1944,Z1944⟩,⟨Z2668,(R Z6904 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4030 u8 8),Z7797,(R (R Z273 u8 8) u14 14)⟩,⟨Z1389,(R (R Z5234 u79 79) u87 87),Z1389,Z1389⟩,⟨Z2095,Z5787,Z2095,Z2095⟩,⟨(R (R Z2862 u54 54) u64 64),Z7075,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4520,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u62 Z1534 62),(R Z5330 u87 87),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 Z2276 107),Z6204,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3100 u128 128),(R Z7248 u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1023,(R (R (R Z4770 u8 8) u79 79) u87 87),Z1023,Z1023⟩,⟨Z1755,Z5502,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6745,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,(R Z7502 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,Z7676,(R u65 Z69 65)⟩,⟨Z1219,(R Z4873 u8 8),Z1219,Z1219⟩,⟨Z2017,Z5718,Z2017,Z2017⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6943 u70 70),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4216 u79 79),(R (R Z7848 u64 64) u128 128),(R u80 Z384 80)⟩,⟨Z1411,(R Z5264 u79 79),Z1411,Z1411⟩,⟨Z2179,Z5817,Z2179,Z2179⟩,⟨(R u113 Z2924 113),Z7113,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4566,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,Z5377,Z1581,Z1581⟩,⟨(R u109 Z2320 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3153 u126 126),(R (R Z7410 u64 64) u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1039,(R Z4789 u8 8),Z1039,Z1039⟩,⟨(R u107 Z1815 107),(R Z5541 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,Z7539,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R Z7734 u28 28),(R u65 Z130 65)⟩,⟨(R Z1250 u87 87),(R Z4893 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨(R (R u118 Z2782 118) u126 126),(R Z6973 u70 70),(R (R u118 Z2782 118) u126 126),(R (R u118 Z2782 118) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4284,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R Z5282 u79 79),Z1477,Z1477⟩,⟨(R u43 Z2224 43),Z5846,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7151 u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z941,Z4602,Z941,Z941⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5425 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2356 109),(R (R (R Z6565 u28 28) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3255,Z7432,Z3255,Z3255⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4807 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1859,(R Z5561 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3578,(R (R Z7577 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3910,(R (R (R Z7762 u28 28) u64 64) u128 128),(R Z192 u76 76)⟩,⟨(R u26 Z1314 26),(R Z5205 u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2078,Z5765,Z2078,Z2078⟩,⟨Z2819,(R Z7003 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4392 u87 87),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1510,(R Z5309 u79 79),Z1510,Z1510⟩,⟨Z2242,(R (R Z6028 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3044 107),Z7200,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z992,Z4676,Z992,Z992⟩,⟨(R u80 Z1659 80),Z5463,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6712 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3357,Z7459,Z3357,Z3357⟩⟩,⟨⟨Z1132,(R Z4838 u8 8),Z1132,Z1132⟩,⟨Z1884,Z5657,Z1884,Z1884⟩,⟨Z2648,Z6857,Z2648,Z2648⟩,⟨Z3654,Z7612,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36215 ok36215)
