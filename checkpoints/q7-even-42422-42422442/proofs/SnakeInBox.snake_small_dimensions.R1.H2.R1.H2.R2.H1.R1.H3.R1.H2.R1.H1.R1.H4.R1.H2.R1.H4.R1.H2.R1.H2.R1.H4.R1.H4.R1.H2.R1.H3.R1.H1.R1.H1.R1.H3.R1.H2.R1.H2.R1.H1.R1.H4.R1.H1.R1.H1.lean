import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801372) (lf 57349) (lf 57349)) (node (lf 7449403407) (lf 1135039055815114796) (lf 7449403407) (lf 7449403407)) (node (lf 1008921229322191048) (lf 765699907515662356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 68727597867093)) (node (node (lf 9597722763) (lf 112163273834572) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 1080973874617516104) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401457315920) (lf 11812470832) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 8523833459)) (node (node (lf 954862087049461892) (lf 100059182366748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172896167502018) (lf 9298240000213807661152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129453998121) (lf 792726996664057898) (lf 62129453998121) (lf 62129453998121)) (lf 3326229)) (node (node (lf 31339370061863) (lf 954855485616783400) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323595) (lf 1062937482385784844) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399416012) (lf 9003074055346641010738) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3424599))) (node (node (node (lf 1597587) (lf 92369915838504) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 1135012671294242868) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470204565) (lf 9002776801278559600660) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028021)) (node (node (lf 9463480452) (lf 138551351337084) (lf 9463480452) (lf 9463480452)) (node (lf 1414197357364789274) (lf 1144027567935701070) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1876131) (lf 13959954512) (lf 1876131) (lf 1876131)) (lf 139105067245757)) (node (node (lf 1279038238836817932) (lf 1116991671687872540) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 14161362986) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 855787294702420010) (lf 132506789388457) (lf 132506789388457)) (lf 3391789)) (node (node (lf 92919941079177) (lf 9372026945722454507560) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 7010528436916257636364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735759) (lf 1062957276816310340) (lf 140203907735759) (lf 140203907735759)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 136350381572140) (lf 10000375941) (lf 10000375941)) (node (lf 1089971177395601554) (lf 9372080995515052818484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288981) (lf 1062952876085444628) (lf 6510288981) (lf 6510288981)) (lf 8121147447)) (node (node (lf 5435940877) (lf 1135020368882270286) (lf 5435940877) (lf 5435940877)) (node (lf 17114341567) (lf 7600977402648716738632) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 846773497975144484) (lf 7315693637) (lf 7315693637)) (lf 140204578889967)) (node (node (lf 319523) (lf 136352327729180) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 76974940848136) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1098975073886732336) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 11476942986) (lf 1135007169977434156) (lf 11476942986) (lf 11476942986)) (node (lf 1712209) (lf 103363488710668) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 8781713142954398154832) (lf 62129722695761) (lf 62129722695761)) (lf 3482023))) (node (node (node (lf 4899020807) (lf 1144021519816441908) (lf 4899020807) (lf 4899020807)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 855775199403425830) (lf 1728667) (lf 1728667)) (lf 66528306077753)) (node (node (lf 10403094675) (lf 1117024662070427760) (lf 10403094675) (lf 10403094675)) (node (lf 1614019) (lf 9371900864724097204300) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1098981674178215972) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 1135023662652096540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 107761266884616) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 8781695110963702595632) (lf 68726792233005) (lf 68726792233005)) (lf 3375437)) (node (node (lf 11068532859376786292748) (lf 954875276826345516) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7583965261) (lf 747685508603494414) (lf 7583965261) (lf 7583965261)) (lf 132506789224625) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 116559171977244) (lf 1138821) (lf 1138821)) (node (lf 11142328850567661961230) (lf 1144052852273938476) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1080987069898653896) (lf 10738630676) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 68727329300565)) (node (node (lf 10403045515) (lf 116561320345684) (lf 10403045515) (lf 10403045515)) (node (lf 135252212596902) (lf 927853686309896268) (lf 135252212596902) (lf 135252212596902)) (node (lf 123709823778976) (lf 12617777208) (lf 123709823778976) (lf 123709823778976)) (lf 1007723)) (node (node (lf 10738630792) (lf 113254932512796) (lf 10738630792) (lf 10738630792)) (node (lf 8412670172895966150788) (lf 9372081019704308629600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 8707655929791062081578) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473693)) (node (node (lf 57727112241161) (lf 1144006672784916520) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 6493992581253686394892) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 127555966140472) (lf 69826572574823) (lf 69826572574823)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 107214463729708) (lf 1409359877) (lf 1409359877)) (node (lf 131954281685160) (lf 7822338320538517733428) (lf 131954281685160) (lf 131954281685160)) (node (lf 1098995421161226388) (lf 8707655917696434176020) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664461525)) (node (node (lf 112159649513604) (lf 139651064529022) (lf 112159649513604) (lf 112159649513604)) (node (lf 12886450356) (lf 1135023667215827028) (lf 12886450356) (lf 12886450356)) (node (lf 1990891) (lf 15839002732) (lf 1990891) (lf 1990891)) (lf 1139548161054703836)) (node (node (lf 12819112079) (lf 918834384642424860) (lf 12819112079) (lf 12819112079)) (node (lf 57729259970569) (lf 14161412144) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 12617859114) (lf 136905372803273) (lf 136905372803273)) (lf 3440943)) (node (node (lf 128104447402121) (lf 918833285130780716) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 93467883945996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374758) (lf 1071971073140834384) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 954868686333313078) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 129752305074196) (lf 8120967257) (lf 8120967257)) (lf 7986798647)) (node (node (lf 3288440841) (lf 1080980471888609364) (lf 3288440841) (lf 3288440841)) (node (lf 106115691421857) (lf 8265069196502723313736) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 801730897383931940) (lf 6778560549) (lf 6778560549)) (lf 140204511772862)) (node (node (lf 1368227) (lf 1117002666804314140) (lf 1368227) (lf 1368227)) (node (lf 1044949476249747652) (lf 1062937482117349384) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846282987) (lf 1044938479454978096) (lf 16846282987) (lf 16846282987)) (lf 3178821)) (node (node (lf 128654337392778) (lf 113262583201836) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465229) (lf 855787292689154060) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992464) (lf 130857453863016) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619))) (node (node (node (lf 11342520455) (lf 107215270101046) (lf 11342520455) (lf 11342520455)) (node (lf 134702859460773) (lf 9150593966940080570422) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126020867216195738) (lf 792727003643379754) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 13872496543862660726840)) (node (node (lf 1220629) (lf 1144046259834699888) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 9372081008709192351820) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 9003074047650059616292) (lf 15638257831) (lf 15638257831)) (lf 3326217)) (node (node (lf 88859811120682653817520134) (lf 1135030259721961500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 78074720927756) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 129754184122416) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490125)) (node (node (lf 3288653839) (lf 1135019264605519916) (lf 3288653839) (lf 3288653839)) (node (lf 7584096337) (lf 846767998940528654) (lf 7584096337) (lf 7584096337)) (lf 1085498367650955440) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 131952334995484) (lf 1138823) (lf 1138823)) (node (lf 401453) (lf 9150404814656219037748) (lf 401453) (lf 401453)) (node (lf 1728707) (lf 846766899831537684) (lf 1728707) (lf 1728707)) (lf 139104933028083)) (node (node (lf 1155085) (lf 131954281570416) (lf 1155085) (lf 1155085)) (node (lf 66524279136309) (lf 1117004870659801164) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 107764757299268) (lf 843877) (lf 843877)) (lf 17114816755)) (node (node (lf 1310856) (lf 136347495268380) (lf 1310856) (lf 1310856)) (node (lf 5302181895) (lf 9372081032898448162936) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803303) (lf 846774597889441834) (lf 136905372803303) (lf 136905372803303)) (lf 3227941)) (node (node (lf 31338833158153) (lf 918839888374759464) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 8707601870102859120652) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735147) (lf 1099008059235991608) (lf 8523735147) (lf 8523735147)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 12886237228) (lf 2483134469) (lf 2483134469)) (node (lf 7717969971) (lf 9371864822732938641460) (lf 7717969971) (lf 7717969971)) (node (lf 974937) (lf 846774596413046804) (lf 974937) (lf 974937)) (lf 9298276040563618513108)) (node (node (lf 122887) (lf 954875282128011340) (lf 122887) (lf 122887)) (node (lf 138551351550132) (lf 1135030264285593696) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990819) (lf 6567806592340562624548) (lf 1990819) (lf 1990819)) (lf 9335178535360133824700)) (node (node (lf 104464343318670) (lf 1135007169977434140) (lf 104464343318670) (lf 104464343318670)) (node (lf 99135754527527676485877768) (lf 1728700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 129753781469226) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309875)) (node (node (lf 128104984289417) (lf 1135006070465789996) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858267791) (lf 7010555458514021908492) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712696983758) (lf 15973449838) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3244397))) (node (node (node (lf 2617319431) (lf 927848737702264884) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 1135012671428460598) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007643) (lf 801730904363253796) (lf 1007643) (lf 1007643)) (lf 16712130743)) (node (node (lf 1225005487863463944) (lf 1080987068958376032) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 106115624304816) (lf 9371954905720602493000) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241445) (lf 97867541135396) (lf 15638241445) (lf 15638241445)) (lf 3162371)) (node (node (lf 29140078370853) (lf 954875276826345500) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249731208) (lf 7674638242969750470664) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 7674728336952530599984) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 24741897609229) (lf 136352327729196) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 12617613324) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107241) (lf 3449251))) (node (node (node (lf 13490004101) (lf 954870335600754742) (lf 13490004101) (lf 13490004101)) (node (lf 1098981675319574692) (lf 9298239977124063477814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832804045) (lf 855777398426681386) (lf 14832804045) (lf 14832804045)) (lf 16712122612)) (node (node (lf 10182836931262867980292) (lf 819747494782369820) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97926681115941660810297348) (lf 8855446078252865290324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 846773498109362214) (lf 15503777959) (lf 15503777959)) (lf 3408145)) (node (node (lf 1035920284480454790) (lf 1144046255204073500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 81373255860236) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1062947375842525234) (lf 139104127639757) (lf 139104127639757)) (lf 3490127)) (node (node (lf 7449485327) (lf 1080980466318344236) (lf 7449485327) (lf 7449485327)) (node (lf 123709085573321) (lf 846774596010393614) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 138549404860444) (lf 1204363) (lf 1204363)) (node (lf 925745) (lf 954868686199095348) (lf 925745) (lf 925745)) (node (lf 64327135043605) (lf 6567806583544469602324) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 5167620109) (lf 136352328081528) (lf 5167620109) (lf 5167620109)) (node (lf 1405189058262908980) (lf 1008919579114340430) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1892581) (lf 1540256) (lf 1892581) (lf 1892581)) (lf 208915598884980)) (node (node (lf 1269899) (lf 105565196288028) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 1062965519932293132) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 97867943788586) (lf 136904835915945) (lf 136904835915945)) (lf 3162407)) (node (node (lf 57728186064937) (lf 1135012670488936488) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117504253868195217548) (lf 6494019602851450667020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 1062953978281427006) (lf 140203907735787) (lf 140203907735787)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 113262784528428) (lf 9463472261) (lf 9463472261)) (node (lf 819754100241744018) (lf 9371954894725486215220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728711) (lf 103364025581588) (lf 1728711) (lf 1728711)) (lf 9298262528114529304756)) (node (node (lf 13892706439) (lf 1135019269370642508) (lf 13892706439) (lf 13892706439)) (node (lf 1040447) (lf 1144046259633373296) (lf 1040447) (lf 1040447)) (node (lf 7852597349) (lf 9002776810074652622884) (lf 7852597349) (lf 7852597349)) (lf 14093884496544902398014)) (node (node (lf 1843361) (lf 113262583201820) (lf 1843361) (lf 1843361)) (node (lf 110514274869385) (lf 1062965524495695952) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 9002812845468741419056) (lf 7449976939) (lf 7449976939)) (lf 3277113)) (node (node (lf 1044931881915941000) (lf 954863182198259756) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 936862535504150670) (lf 96766418878476) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1116991674574110772) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741530132) (lf 7822338321638029361206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2056413) (lf 11007164452) (lf 2056413) (lf 2056413)) (lf 17114783927)) (node (node (lf 1225023082331226120) (lf 1135030264486920288) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1597507) (lf 8855365009061525962828) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 11006312484) (lf 16443547845) (lf 16443547845)) (lf 3293443)) (node (node (lf 125906229469349) (lf 1144026463994478620) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996939) (lf 882808890184990728) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478765) (lf 8707800048277673082928) (lf 68726792478765) (lf 68726792478765)) (lf 3162443)) (node (node (lf 59926672416805) (lf 1008916274136809516) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418185) (lf 114358605185036) (lf 62127843418185) (lf 62127843418185)) (lf 132507192074417) (lf 3375485))) (node (node (node (lf 1138699) (lf 1080971125167358006) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 918844288031883336) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 1098971778305130538) (lf 778319) (lf 778319)) (lf 2056315)) (node (node (lf 14295408787) (lf 1008898681950502940) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243913) (lf 11140530214) (lf 62129454243913) (lf 62129454243913)) (lf 3178773)) (node (node (lf 26940786663461) (lf 810740295393443880) (lf 26940786663461) (lf 26940786663461)) (node (lf 12248998395249496195084) (lf 792721504743063564) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127590605) (lf 1098981675117740082) (lf 139104127590605) (lf 139104127590605)) (lf 3473749)) (node (node (lf 4228210703) (lf 1117015860944044076) (lf 4228210703) (lf 4228210703)) (node (lf 132505178579145) (lf 12617629710) (lf 132505178579145) (lf 132505178579145)) (lf 2007157) (lf 107214463729692))))) (node (node (node (node (node (lf 155655) (lf 112155286593564) (lf 155655) (lf 155655)) (node (lf 7449600015) (lf 1144046255204073516) (lf 7449600015) (lf 7449600015)) (node (lf 1080978823360118984) (lf 801728704534691860) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 68727597867061)) (node (node (lf 10403029131) (lf 113262583898190) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 1117002671636545608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 193520556818520) (lf 103366039699506) (lf 193520556818520) (lf 193520556818520)) (lf 8523833451)) (node (node (lf 3691175955) (lf 12885262364) (lf 3691175955) (lf 3691175955)) (node (lf 7822338331541218279556) (lf 9372026976508780085344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 846773498377797674) (lf 66527500509225) (lf 66527500509225)) (lf 3375389)) (node (node (lf 57727649128487) (lf 1008898681950535720) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871749) (lf 1098966279404814348) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 129754318340146) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 107213658357800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12886352040) (lf 1144019870549000244) (lf 12886352040) (lf 12886352040)) (node (lf 1098999269653364932) (lf 6567833605142233874452) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641205973)) (node (node (lf 112159649513604) (lf 138551351017539) (lf 112159649513604) (lf 112159649513604)) (node (lf 1414197357364723738) (lf 1008922877649223764) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1925351) (lf 1062977066146562152) (lf 1925351) (lf 1925351)) (lf 139104664527069)) (node (node (lf 156132597465100) (lf 1144013269854748700) (lf 156132597465100) (lf 156132597465100)) (node (lf 57729259987013) (lf 116011094638640) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 882808892466692138) (lf 136904835899593) (lf 136904835899593)) (lf 3457325)) (node (node (lf 128104447402149) (lf 9372080988917983051816) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 7231889365801174908940) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 13154877508) (lf 140203773485263) (lf 140203773485263)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 136352529055788) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 900825490804768822) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1098981673104474132) (lf 5973385289) (lf 5973385289)) (lf 8523800691)) (node (node (lf 3288457225) (lf 1144027568137027662) (lf 3288457225) (lf 3288457225)) (node (lf 17114325175) (lf 7822338331533634011208) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 140204578889919)) (node (node (lf 352291) (lf 138551351017500) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 78074452492296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 11811618864) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 15704875170) (lf 1144014369366392876) (lf 15704875170) (lf 15704875170)) (node (lf 44535523156041) (lf 1062926485121597452) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 129756331606096) (lf 62129722695729) (lf 62129722695729)) (lf 3506545))) (node (node (node (lf 4899020805) (lf 105565330522147) (lf 4899020805) (lf 4899020805)) (node (lf 134702322573477) (lf 8855392018564662329398) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 1062940782262845478) (lf 2056395) (lf 2056395)) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 8855446073854818779212) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 12617809956) (lf 16040927463) (lf 16040927463)) (lf 3178761)) (node (node (lf 1026919682161262724) (lf 1144030862041055260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772278987) (lf 114358336749576) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630988) (lf 127555160834096) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391821)) (node (node (lf 3288686631) (lf 1008918473160097836) (lf 3288686631) (lf 3288686631)) (node (lf 62128917192777) (lf 765699907113009166) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587536) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 116561319460892) (lf 1204357) (lf 1204357)) (node (lf 11142328850567661928462) (lf 864791196093300788) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 696403) (lf 6493992585651732906004) (lf 696403) (lf 696403)) (lf 68727329169461)) (node (node (lf 11476787339) (lf 123158188548192) (lf 11476787339) (lf 11476787339)) (node (lf 135252682399910) (lf 954875284074168396) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101296800) (lf 129753110380600) (lf 15101296800) (lf 15101296800)) (lf 17114833147)) (node (node (lf 10738630792) (lf 116553870049308) (lf 10738630792) (lf 10738630792)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 9002803834970951778346) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490077)) (node (node (lf 31339370061861) (lf 864790095776350248) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306960662733) (lf 6567779557548658819084) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574799) (lf 134153036005432) (lf 69826572574799) (lf 69826572574799)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 100066497314860) (lf 2483101701) (lf 2483101701)) (node (lf 131954281685160) (lf 8855355988668131672116) (lf 131954281685160) (lf 131954281685160)) (node (lf 9003002017000365523092) (lf 9002803822876323872788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 13691363460) (lf 918844280247222307) (lf 13691363460) (lf 13691363460)) (node (lf 138551351550132) (lf 1144030866470584404) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925315) (lf 16375873652) (lf 1925315) (lf 1925315)) (lf 1139548161054703804)) (node (node (lf 12819062927) (lf 1008906378532012060) (lf 12819062927) (lf 12819062927)) (node (lf 57729796874249) (lf 1728568) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 104465013653546) (lf 136905372803241) (lf 136905372803241)) (lf 3457327)) (node (node (lf 97318121808009) (lf 1008905279020367916) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929465358) (lf 6567833600744187363340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796814) (lf 13960183888) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 878301994975412276) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 1008911881861857334) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 134150351650836) (lf 8120901705) (lf 8120901705)) (lf 16712130803)) (node (node (lf 5435924489) (lf 1117009268907638868) (lf 5435924489) (lf 5435924489)) (node (lf 106115691323553) (lf 8855365006862502707272) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906709733) (lf 846774597486788644) (lf 15906709733) (lf 15906709733)) (lf 140204511707326)) (node (node (lf 1400995) (lf 1135017065582231580) (lf 1400995) (lf 1400995)) (node (lf 936859236700815496) (lf 10738532360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1062952877964492848) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 26941055131685) (lf 116561118134316) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 936852085981970444) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 134155988795496) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375481))) (node (node (node (lf 13490004103) (lf 918841538581725238) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460757) (lf 9298167919530025418806) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101305045) (lf 801734202898137130) (lf 15101305045) (lf 15101305045)) (lf 13872496542763149099064)) (node (node (lf 46731190509587) (lf 1135043458626453624) (lf 46731190509587) (lf 46731190509587)) (node (lf 55531042054213) (lf 8265096221399022469198) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047)) (lf 3244301)) (node (node (lf 127005875314855) (lf 1144037459110920220) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162635) (lf 6272559594774731063308) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824881924623227781164) (lf 130853695766576) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359055)) (node (node (lf 7449485351) (lf 1144026463994478636) (lf 7449485351) (lf 7449485351)) (node (lf 114912858317001) (lf 8781397854696597929998) (lf 114912858317001) (lf 114912858317001)) (lf 1085497268139327664) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 131954482479132) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 900825490670551092) (lf 7583703085) (lf 7583703085)) (node (lf 1990867) (lf 9002749779680795328532) (lf 1990867) (lf 1990867)) (lf 136905641320661)) (node (node (lf 1946263563) (lf 131954281152579) (lf 1946263563) (lf 1946263563)) (node (lf 66524279136297) (lf 1135019269169315916) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 127555966599272) (lf 876647) (lf 876647)) (lf 17114816747)) (node (node (lf 1269787) (lf 138546786959388) (lf 1269787) (lf 1269787)) (node (lf 6912794631) (lf 87970326142988) (lf 6912794631) (lf 6912794631)) (node (lf 132506789404873) (lf 7010564482205951082538) (lf 132506789404873) (lf 132506789404873)) (lf 3260709)) (node (node (lf 57728185999397) (lf 954868685393788968) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 9002749775282748817420) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 15838576696) (lf 7449927759) (lf 7449927759)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 12885450796) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 8855446060660679245876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729111) (lf 8707664924895688933396) (lf 729111) (lf 729111)) (lf 9298276040563618513076)) (node (node (lf 5301723143) (lf 954875284275494988) (lf 5301723143) (lf 5301723143)) (node (lf 1564735) (lf 1144037463540351072) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 765702100364902436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1139544861982818492)) (node (node (lf 12751995022) (lf 1144014369366392860) (lf 12751995022) (lf 12751995022)) (node (lf 99135754527527676485861384) (lf 1540191) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 134151828045866) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522869)) (node (node (lf 1044931881915957412) (lf 1144013269854748716) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131405666967695) (lf 7231916387398939181068) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 16376103028) (lf 1974385) (lf 1974385)) (lf 3309933))) (node (node (node (lf 9597689991) (lf 954870335466537012) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 1144019870683217974) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765696389844098957338) (lf 90170691354660) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 17114783987)) (node (node (lf 1225023080049508360) (lf 1117015863829921888) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 106115624304800) (lf 9372026963314640552008) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443613413) (lf 103365099323428) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 88255274414894044227608610) (lf 1080976068271767580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 96766150443016) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8707746005082144538672) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 59926403964965) (lf 138551351017516) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223439) (lf 7674728317161321299980) (lf 6510223439) (lf 6510223439)) (lf 132507192107217) (lf 3506553))) (node (node (node (lf 110512261111941) (lf 1008906383028650038) (lf 110512261111941) (lf 110512261111941)) (node (lf 1098981675319574676) (lf 9372026953419035902006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980353237) (lf 882798996190953514) (lf 16980353237) (lf 16980353237)) (lf 136905708437736)) (node (node (lf 10182981059645083369476) (lf 105564390883356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115943859833552900) (lf 9150593983432754987092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 96768163708966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457297)) (node (node (lf 8486322021408760414342) (lf 1135043453861691420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 738678309214519308) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 1098976173398360114) (lf 139104396091621) (lf 139104396091621)) (lf 3539279)) (node (node (lf 4228210727) (lf 1135023662652096556) (lf 4228210727) (lf 4228210727)) (node (lf 132505178595529) (lf 8781451897892126474254) (lf 132505178595529) (lf 132505178595529)) (lf 16577880243) (lf 107214463729699)))) (node (node (node (node (lf 1335435) (lf 138551552344092) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 1008911881727639604) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623812) (lf 765693304271880212) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 134706483601589)) (node (node (lf 5167751181) (lf 136352327729219) (lf 5167751181) (lf 5167751181)) (node (lf 4228276267) (lf 1080977173152399438) (lf 4228276267) (lf 4228276267)) (node (lf 1925349) (lf 12751994942) (lf 1925349) (lf 1925349)) (lf 208915598884972)) (node (node (lf 1279038238836817932) (lf 900818886352863260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843527) (lf 1071933684510777356) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 1062942977796014122) (lf 128108608430249) (lf 128108608430249)) (lf 3309863)) (node (node (lf 57727649128457) (lf 8855392010868080934952) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 6567806579146423091212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090831) (lf 12752224318) (lf 132507192090831) (lf 132507192090831)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 123156241842220) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177462849698) (lf 9298239976024551850036) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023635) (lf 1062930883168108564) (lf 2023635) (lf 2023635)) (lf 9298276040562678857908)) (node (node (lf 113259295359110) (lf 954876383787122766) (lf 113259295359110) (lf 113259295359110)) (node (lf 8523341879) (lf 1135043458425127032) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 93469494558756) (lf 7047258181) (lf 7047258181)) (lf 14093884496544365527102)) (node (node (lf 15101075617) (lf 116561118134300) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035271) (lf 15570985064) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255283307) (lf 97868346441776) (lf 8255283307) (lf 8255283307)) (lf 3359035)) (node (node (lf 368683) (lf 1008906378532012076) (lf 368683) (lf 368683)) (node (lf 1071971074416656526) (lf 846774595876175884) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489)) (lf 3375473))) (node (node (node (lf 13355835527) (lf 1116999922052169780) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995749) (lf 8855355989767643299894) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810587) (lf 765703206855852070) (lf 1810587) (lf 1810587)) (lf 16577781943)) (node (node (lf 1225023082331209736) (lf 1144037461594194016) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 565315) (lf 8265096220299510841420) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 882808892064038948) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 810740302977712260) (lf 1080977167783411740) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291179273090748661770) (lf 936852085713534984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 8781587024572645507120) (lf 68727060930637) (lf 68727060930637)) (lf 3244363)) (node (node (lf 59926672416781) (lf 1080973869248479276) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 9003074034455920082956) (lf 5436448841) (lf 5436448841)) (lf 132507191877809) (lf 3391869))) (node (node (node (lf 1006739467) (lf 109964049014856) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930803) (lf 927851487286640712) (lf 34638441930803) (lf 34638441930803)) (node (lf 1040479) (lf 11409817642) (lf 1040479) (lf 1040479)) (lf 8523849851)) (node (node (lf 12147925125) (lf 1080956277062172700) (lf 12147925125) (lf 12147925125)) (node (lf 117111478853765) (lf 9372062998708729348180) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642341) (lf 1044938478783889446) (lf 66528037642341) (lf 66528037642341)) (lf 3227925)) (node (node (lf 31338833174565) (lf 819747494782402600) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124497688531386380) (lf 103364831576076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167116) (lf 12617924658) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490133)) (node (node (lf 7449600043) (lf 1135030259721961516) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353741) (lf 8781587005880947834894) (lf 132506252353741) (lf 132506252353741)) (lf 68727597867123) (lf 100066497314844))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567661961254) (lf 1135043453861691436) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1080987069898670284) (lf 87970862792724) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 66528306045013)) (node (node (lf 11476770955) (lf 113262785462350) (lf 11476770955) (lf 11476770955)) (node (lf 104465887019174) (lf 1135017070146060360) (lf 104465887019174) (lf 104465887019174)) (node (lf 193520556818512) (lf 1062947379332612146) (lf 193520556818512) (lf 193520556818512)) (lf 1040507)) (node (node (lf 3691175943) (lf 109955994976284) (lf 3691175943) (lf 3691175943)) (node (lf 8412634141899923931268) (lf 9298276029010826690656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 7010555475006696325162) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391773)) (node (node (lf 31338833174537) (lf 1116985074618040360) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301381) (lf 10738565132) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135039063399366860) (lf 134152364916786) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3391835))) (node (node (node (lf 1089541) (lf 878301994170105896) (lf 1089541) (lf 1089541)) (node (lf 16107577512) (lf 9150485879449511854132) (lf 16107577512) (lf 16107577512)) (node (lf 990909030104334484) (lf 792714902036152340) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641205941)) (node (node (lf 112159649513604) (lf 138551552901244) (lf 112159649513604) (lf 112159649513604)) (node (lf 1414197356559417370) (lf 1080980471687282772) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1990887) (lf 15570567272) (lf 1990887) (lf 1990887)) (lf 139104664527037)) (node (node (lf 10805797007) (lf 105565330522140) (lf 10805797007) (lf 10805797007)) (node (lf 57729796874309) (lf 950363986791481392) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 936852087995236394) (lf 136904835899561) (lf 136904835899561)) (lf 3506477)) (node (node (lf 97318121824393) (lf 819754091852234796) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 8707628891700623392780) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 1044949475376562256) (lf 140203773452495) (lf 140203773452495)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 138549404860460) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 918839889314283574) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901717) (lf 12617678868) (lf 8120901717) (lf 8120901717)) (lf 8523800679)) (node (node (lf 5435940873) (lf 1008922875703066708) (lf 5435940873) (lf 5435940873)) (node (lf 139650863194294) (lf 8265060189303468556360) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852564549) (lf 9002803831672416895012) (lf 7852564549) (lf 7852564549)) (lf 140204578824383)) (node (node (lf 417827) (lf 139650862661660) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 882808892869345328) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 128654337392778) (lf 109964048269356) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750412365) (lf 1098955282677432332) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 130855843250256) (lf 62129722499121) (lf 62129722499121)) (lf 3309941))) (node (node (node (lf 4899282953) (lf 105565331415094) (lf 4899282953) (lf 4899282953)) (node (lf 134702322573461) (lf 9150539923744552026166) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 1071947981517602854) (lf 1663131) (lf 1663131)) (lf 13872496543863466033208)) (node (node (lf 12013756563) (lf 1135039060579942512) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 104464611000356) (lf 16577798375) (lf 16577798375)) (lf 3211529)) (node (node (lf 1368103) (lf 1080987063388209180) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 134149546344456) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 8781713125362212110384) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3440973)) (node (node (lf 3288686607) (lf 1080976068271767596) (lf 3288686607) (lf 3288686607)) (node (lf 6510223433) (lf 792721504877281294) (lf 6510223433) (lf 6510223433)) (lf 1085498367919587504) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 123156241842204) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 6567779561946705330196) (lf 680003) (lf 680003)) (lf 112434528969722038816768052)) (node (node (lf 11476885643) (lf 123158390112352) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220161190) (lf 1008918479602712652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709823778976) (lf 1310776) (lf 123709823778976) (lf 123709823778976)) (lf 16980599027)) (node (node (lf 1310868) (lf 123151745122332) (lf 1310868) (lf 1310868)) (node (lf 5302198343) (lf 9372063014101892137072) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205487591464) (lf 96768432144426) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522845)) (node (node (lf 26940786647049) (lf 8855247895680004816936) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 738667308461096972) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 1540152) (lf 8523751535) (lf 8523751535)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 107214597963820) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9150503893848021368884) (lf 1466419) (lf 1466419)) (node (lf 729171) (lf 96766955749396) (lf 729171) (lf 729171)) (lf 139104664330421)) (node (node (lf 1171471) (lf 1080973872671359048) (lf 1171471) (lf 1171471)) (node (lf 16913006781) (lf 1080987068757049440) (lf 16913006781) (lf 16913006781)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283)) (lf 1139548161054572732)) (node (node (lf 10738679950) (lf 1080963973643681820) (lf 10738679950) (lf 10738679950)) (node (lf 99135754527527676485877828) (lf 116012436914256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 8707746001783609655338) (lf 132506789159081) (lf 132506789159081)) (lf 3522863)) (node (node (lf 128104984289445) (lf 1080962874132037676) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929432590) (lf 792710503989641228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374734) (lf 15570796648) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 105565197197364) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 1080969475899916342) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007691) (lf 765702107344224292) (lf 1007691) (lf 1007691)) (lf 17114800375)) (node (node (lf 5436219405) (lf 1135023667417153620) (lf 5436219405) (lf 5436219405)) (node (lf 106115557105825) (lf 9150512912042392404040) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443580645) (lf 8707664933691781955620) (lf 16443580645) (lf 16443580645)) (lf 140204243271870)) (node (node (lf 1466531) (lf 1144024264971190300) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 90169080578056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1098981674983522352) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 26941055131661) (lf 123158187999276) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1062952875548573708) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 134156257230956) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3408249))) (node (node (node (lf 110512261111943) (lf 927848737836482614) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702322458773) (lf 9371954895824997842998) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 93469226237994) (lf 15101305037) (lf 15101305037)) (lf 136905775554793)) (node (node (lf 46731190509573) (lf 92361929850908) (lf 46731190509573) (lf 46731190509573)) (node (lf 46734143692805) (lf 8855446074954330406990) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 819747502366670982) (lf 1117024657037197340) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551710789) (lf 6493920523659648335884) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 134152230699056) (lf 139104396091627) (lf 139104396091627)) (lf 3408207)) (node (node (lf 4228259855) (lf 1135020364117164076) (lf 4228259855) (lf 4228259855)) (node (lf 123709085573325) (lf 846773496498749454) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 136350381572124) (lf 1335431) (lf 1335431)) (node (lf 401449) (lf 918839889180065844) (lf 401449) (lf 401449)) (node (lf 1728659) (lf 90169885884436) (lf 1728659) (lf 1728659)) (lf 136905641320629)) (node (node (lf 1946263557) (lf 131954483134576) (lf 1946263557) (lf 1946263557)) (node (lf 66524279119913) (lf 1144026468424073292) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 129754989854828) (lf 942183) (lf 942183)) (lf 2072701)) (node (node (lf 237595) (lf 139646432804892) (lf 237595) (lf 237595)) (node (lf 13893181639) (lf 950367282910494732) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 8707664936990316838954) (lf 132506789404841) (lf 132506789404841)) (lf 3309861)) (node (node (lf 57727112224777) (lf 1008911880922333224) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 90169349013516) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 16375513144) (lf 8523735119) (lf 8523735119)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 13087801388) (lf 4630683653) (lf 4630683653)) (node (lf 100617462112403) (lf 9150593965840568942644) (lf 100617462112403) (lf 100617462112403)) (node (lf 974919) (lf 9002812830075578630164) (lf 974919) (lf 974919)) (lf 9298276040563618382004)) (node (node (lf 647183) (lf 1008918479804039244) (lf 647183) (lf 647183)) (node (lf 516151) (lf 1117024661869101168) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 846770199440212004) (lf 1876069) (lf 1876069)) (lf 2089087)) (node (node (lf 12751945870) (lf 109964048269340) (lf 12751945870) (lf 12751945870)) (node (lf 114912455614661) (lf 950373883738456132) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 801737494453698608) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424567)) (node (node (lf 1044928033423917192) (lf 105565330522156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532684431) (lf 8707655913298387664908) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 114362363281476) (lf 62129856946281) (lf 62129856946281)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 1008913530995081268) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 8855337975369133785142) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 103365100175396) (lf 1810643) (lf 1810643)) (lf 16577880247)) (node (node (lf 10035389090457404407816) (lf 1117015865977405536) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 106115624206496) (lf 9372081006510169096264) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676933) (lf 1062939679261130788) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 936823494652919816) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 107763951239216) (lf 1941613) (lf 1941613)) (lf 3408201)) (node (node (lf 59926403964941) (lf 139650862661676) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 107761535320076) (lf 7583965263) (lf 7583965263)) (lf 132507192107185) (lf 3187075))) (node (node (node (lf 13490266249) (lf 1008913531129298998) (lf 13490266249) (lf 13490266249)) (node (lf 1098977826827436180) (lf 9298276005921082507318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 1044928582776586282) (lf 16980353229) (lf 16980353229)) (lf 16712122600)) (node (node (lf 83418980840616371454885892) (lf 900812289282998300) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 117111747322053) (lf 9298167936022699835476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 846774597621006374) (lf 1908841) (lf 1908841)) (lf 3490065)) (node (node (lf 1035927981061849222) (lf 1144050653250650140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 747685508469276684) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 11945836594) (lf 132507057823949) (lf 132507057823949)) (lf 3391829)) (node (node (lf 2886000655) (lf 1144030862041055276) (lf 2886000655) (lf 2886000655)) (node (lf 132506252353743) (lf 1071934784022183950) (lf 132506252353743) (lf 132506252353743)) (lf 16846315699) (lf 10939105308)))) (node (node (node (node (lf 1597579) (lf 139648916504604) (lf 1597579) (lf 1597579)) (node (lf 7583703085) (lf 1080969475765698612) (lf 7583703085) (lf 7583703085)) (node (lf 12544182333624451366932) (lf 846770198366470164) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 139104933028069)) (node (node (lf 42334217805837) (lf 136352529645688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414164371210584090) (lf 1117005970171428942) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1990885) (lf 1062957274937262148) (lf 1990885) (lf 1990885)) (lf 1711436586065756268)) (node (node (lf 156132597514260) (lf 918833285130780700) (lf 156132597514260) (lf 156132597514260)) (node (lf 13893165191) (lf 116012436684880) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 1098971775351849002) (lf 136905372803301) (lf 136905372803301)) (lf 3326247)) (node (node (lf 57728185999369) (lf 9150666016837537234984) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 765688906225369100) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 936856487249707076) (lf 140203907735783) (lf 140203907735783)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 123158389325868) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 9372026952319524274228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023623) (lf 1098959680723943444) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 1006739465) (lf 1008919579315667022) (lf 1006739465) (lf 1006739465)) (node (lf 12953575607) (lf 1144050657679884408) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 6567833613938326896676) (lf 7047258149) (lf 7047258149)) (lf 14093884494345342271550)) (node (node (lf 15101075617) (lf 123158187999260) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614601) (lf 16376291444) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742795) (lf 103365904629808) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 352267) (lf 1080963973643681836) (lf 352267) (lf 352267)) (node (lf 1071971074416623758) (lf 8707664920497642422284) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856913457) (lf 8781695128555888640080) (lf 62129856913457) (lf 62129856913457)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 103915996995733) (lf 9150503894947532996662) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728715) (lf 792724804620124198) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702)) (node (node (lf 1812111379) (lf 1144037463741677664) (lf 1812111379) (lf 1812111379)) (node (lf 581699) (lf 9150539935839179931724) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 936852087592583204) (lf 15369543845) (lf 15369543845)) (lf 3326211)) (node (node (lf 1026919682362613922) (lf 1144027563506122780) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13893214411) (lf 1044938476770623496) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930605) (lf 114361021104176) (lf 68727060930605) (lf 68727060930605)) (lf 3293515)) (node (node (lf 59926403915789) (lf 1135017065582231596) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192781) (lf 129751768203276) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856689) (lf 3416479))) (node (node (node (lf 2885787659) (lf 109964250579016) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 954873085050912840) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843297) (lf 1062946279820984368) (lf 1843297) (lf 1843297)) (lf 8389615723)) (node (node (lf 14295408773) (lf 1144006672784883740) (lf 14295408773) (lf 14295408773)) (node (lf 125908377247941) (lf 9372081013107238862932) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 12617826342) (lf 66528037642313) (lf 66528037642313)) (lf 3277077)) (node (node (lf 22542605918217) (lf 105564390916136) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 882793497290637324) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1135039063399416036) (lf 104465550524466) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539285)) (node (node (lf 7449436175) (lf 1144037459110920236) (lf 7449436175) (lf 7449436175)) (node (lf 132506252353737) (lf 114358739402766) (lf 132506252353737) (lf 132506252353737)) (lf 66528306159701) (lf 107214597963804))))) (node (node (node (node (node (lf 1106053) (lf 113262784528412) (lf 1106053) (lf 1106053)) (node (lf 11142328842870677880846) (lf 1144050653250650156) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1080987069898670280) (lf 1062937482922655764) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 66528305913909)) (node (node (lf 13624254603) (lf 116561118781524) (lf 13624254603) (lf 13624254603)) (node (lf 135252682399922) (lf 1144024269400817736) (lf 135252682399922) (lf 135252682399922)) (node (lf 15101296848) (lf 11946688562) (lf 15101296848) (lf 15101296848)) (lf 1007731)) (node (node (lf 10805747849) (lf 112155286667292) (lf 10805747849) (lf 10805747849)) (node (lf 8412670170696942895236) (lf 9372063005305799114848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 7231916403891613597738) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440925)) (node (node (lf 57728185999399) (lf 1134999473395957800) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 6272631652368769122316) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 107764756545592) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 872488965) (lf 107215269986344) (lf 872488965) (lf 872488965)) (node (lf 16107700401) (lf 9371846808334429126708) (lf 16107700401) (lf 16107700401)) (node (lf 1098999269653364884) (lf 846773496901402644) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641074869)) (node (node (lf 13691363466) (lf 139650862964862) (lf 13691363466) (lf 13691363466)) (node (lf 139101174472885) (lf 1117009268706312276) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892547) (lf 1099008062188847212) (lf 1892547) (lf 1892547)) (lf 139104664395965)) (node (node (lf 12819112091) (lf 900819985864507420) (lf 12819112091) (lf 12819112091)) (node (lf 44535120437257) (lf 950373882396278832) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1062952877561839658) (lf 128108474212521) (lf 128108474212521)) (lf 3359023)) (node (node (lf 128104984289447) (lf 105565196288044) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465414) (lf 9002776796880513089548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017742) (lf 1062963873886077008) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 138551552344108) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 927847088569040950) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 9003074038853966594068) (lf 6510288969) (lf 6510288969)) (lf 8523800631)) (node (node (lf 5436219407) (lf 1008922877850550356) (lf 5436219407) (lf 5436219407)) (node (lf 106115691421873) (lf 8855355999663247949896) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564517) (lf 96768029491236) (lf 7852564517) (lf 7852564517)) (lf 140204511772910)) (node (node (lf 1351843) (lf 1080973869248479260) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 765699906710355976) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 936852088397889584) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 128654337392778) (lf 112163071557676) (lf 128654337392778) (lf 128654337392778)) (node (lf 62127843434573) (lf 9395699724) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 8781713156148537688168) (lf 62129454063665) (lf 62129454063665)) (lf 3342709))) (node (node (node (lf 9740205152082650513412) (lf 105565330628662) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 8855446061760190873654) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056347) (lf 11141382182) (lf 2056347) (lf 2056347)) (lf 113643491687329514818043960)) (node (node (lf 945853788618653843) (lf 1144046257687216240) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863)) (lf 3293449)) (node (node (lf 3691323431) (lf 1117015860944044060) (lf 3691323431) (lf 3691323431)) (node (lf 15772246155) (lf 846754804666581004) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 9003074054247129382960) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457357)) (node (node (lf 7449485355) (lf 1117004865827602476) (lf 7449485355) (lf 7449485355)) (node (lf 7583965257) (lf 1071944681774759950) (lf 7583965257) (lf 7583965257)) (lf 1085498367919390896) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 123158389325852) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 8855256909476329340980) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 738671706507608084) (lf 1745107) (lf 1745107)) (lf 112434676543674628493180980)) (node (node (lf 13624500363) (lf 131954281152547) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813353) (lf 1080976073640771660) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101198496) (lf 104466222415934) (lf 15101198496) (lf 15101198496)) (lf 16980599019)) (node (node (lf 1212552) (lf 131948911886364) (lf 1212552) (lf 1212552)) (node (lf 6912811079) (lf 9372081028500401651824) (lf 6912811079) (lf 6912811079)) (node (lf 108807751488355205353373736) (lf 801734195918815274) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178789)) (node (node (lf 57727649128485) (lf 8855256902879259574312) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 846766899294666764) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 12751192120) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 12885262371) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 9298077846437966217268) (lf 3691421747) (lf 3691421747)) (node (lf 729159) (lf 801722101290909716) (lf 729159) (lf 729159)) (lf 134705544077493)) (node (node (lf 122891) (lf 1080973874818842696) (lf 122891) (lf 122891)) (node (lf 16912982196) (lf 1117015865776078944) (lf 16912982196) (lf 16912982196)) (node (lf 1990851) (lf 6494019616045590200356) (lf 1990851) (lf 1990851)) (lf 1139548160517701820)) (node (node (lf 12751995034) (lf 1116992771199516700) (lf 12751995034) (lf 12751995034)) (node (lf 99135164195684672269221896) (lf 1540179) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 9003074050948594499626) (lf 136904835670185) (lf 136904835670185)) (lf 3162419)) (node (node (lf 128104447385737) (lf 1116991671687872556) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967751) (lf 846773496364531724) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788341966) (lf 15839232108) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3195245))) (node (node (node (lf 1006706695) (lf 107215270084660) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 1116998272918945846) (lf 64324987412501) (lf 64324987412501)) (node (lf 614427) (lf 792723705108496420) (lf 614427) (lf 614427)) (lf 16712130791)) (node (node (lf 5436219401) (lf 1080987066810892384) (lf 5436219401) (lf 5436219401)) (node (lf 869299194305052832) (lf 8855446071655795523656) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241477) (lf 9002812838871671652388) (lf 15638241477) (lf 15638241477)) (lf 1148555360443678910)) (node (node (lf 1351717) (lf 927853678659469340) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 91268592222216) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846250155) (lf 12617908272) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 59926672416811) (lf 131954281152556) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465225) (lf 1071960074803331084) (lf 5436465225) (lf 5436465225)) (lf 13577312604388730732592) (lf 3424633))) (node (node (node (lf 11342520453) (lf 954863187500105782) (lf 11342520453) (lf 11342520453)) (node (lf 846776247694688404) (lf 9150666024534118629430) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980386013) (lf 103365502828586) (lf 16980386013) (lf 16980386013)) (lf 136905708437736)) (node (node (lf 46732801187861) (lf 810740295393411100) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 9372081009808703979598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 6494019617145101828134) (lf 16577781927) (lf 16577781927)) (lf 3375377)) (node (node (lf 1035927981128999074) (lf 1135039055815114780) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551710733) (lf 8707529812508821061644) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 103366038847538) (lf 132507057873101) (lf 132507057873101)) (lf 3457359)) (node (node (lf 7449600049) (lf 1008922871206674476) (lf 7449600049) (lf 7449600049)) (node (lf 132505178595533) (lf 96766553096206) (lf 132505178595533) (lf 132505178595533)) (lf 16846332147) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 136352529055772) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 927847088434823220) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 6494019607249497178132) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 3020136461) (lf 136352327729187) (lf 3020136461) (lf 3020136461)) (node (lf 1405154423445291048) (lf 954876383585796174) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 106994141370981130044981282) (lf 134153036365940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711436586065756268)) (node (node (lf 1269907) (lf 819754091852234780) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 950373879980359692) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 9002812842170206535722) (lf 136904835915977) (lf 136904835915977)) (lf 3326245)) (node (node (lf 31339370061833) (lf 1080969474960392232) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 846767998806310924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834702) (lf 936853188714823742) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 112163272884268) (lf 4630814725) (lf 4630814725)) (node (lf 133602945179827) (lf 9298167918430513791028) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038938879508502) (lf 97866467393556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9150688575524852891828)) (node (node (lf 13892706443) (lf 1080976073842098252) (lf 13892706443) (lf 13892706443)) (node (lf 8523341879) (lf 1135039060378615920) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 8707628904894762926116) (lf 7315726437) (lf 7315726437)) (lf 14093884496544902529118)) (node (node (lf 1581217) (lf 112163071557660) (lf 1581217) (lf 1581217)) (node (lf 128106595147973) (lf 1062965523690389572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 8707664940288851722288) (lf 1925227) (lf 1925227)) (lf 3211577)) (node (node (lf 1044931881915957384) (lf 918834384642424876) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1071971074416656582) (lf 9002803818478277361676) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946257) (lf 127556503011396) (lf 62129856946257) (lf 62129856946257)) (lf 3162479))) (node (node (node (lf 13355786375) (lf 1080971125033140276) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 9371846809433940754486) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 1062939682751217700) (lf 1810635) (lf 1810635)) (lf 17114783975)) (node (node (lf 1225023082331226124) (lf 1135030262339436640) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115489988768) (lf 8265069198701746569292) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906676901) (lf 1098968476816965668) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 1135019264605519900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181279307) (lf 9127264264) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 8560226095687728234544) (lf 68727060930667) (lf 68727060930667)) (lf 3424585)) (node (node (lf 26941055082509) (lf 918844280247222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9002947933666353479692) (lf 53331750395977) (lf 53331750395977)) (lf 132507192074449) (lf 3219847))) (node (node (node (lf 900812293645844612) (lf 1080963977066709046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319459988) (lf 9372062982216054931510) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794719) (lf 1062942981286101034) (lf 794719) (lf 794719)) (lf 16712106216)) (node (node (lf 12147925139) (lf 918826688060915740) (lf 12147925139) (lf 12147925139)) (node (lf 112713432342661) (lf 9371954912317672259668) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528037642343) (lf 103365233541158) (lf 66528037642343) (lf 66528037642343)) (lf 3522833)) (node (node (lf 1384489) (lf 1144052852273938460) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 765699906978791436) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 1071960077353467954) (lf 139104396091597) (lf 139104396091597)) (lf 3424597)) (node (node (lf 7449436199) (lf 1080987063388209196) (lf 7449436199) (lf 7449436199)) (node (lf 123709085556937) (lf 936852086116188174) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056519836713138) (lf 13086588956)))) (node (node (node (node (lf 1335443) (lf 139651063988252) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 1116998272784728116) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 8707628896098669903892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139104933028053)) (node (node (lf 81000834017453136196747268) (lf 138551351017507) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1414197357364789290) (lf 1135020368680943694) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1876163) (lf 13154648132) (lf 1876163) (lf 1876163)) (lf 208915598835820)) (node (node (lf 156132597514252) (lf 1080962874132037660) (lf 156132597514252) (lf 156132597514252)) (node (lf 8486430125394151096454) (lf 1728672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 11408965674) (lf 132506789388489) (lf 132506789388489)) (lf 3375405)) (node (node (lf 97318121824421) (lf 9298239969427482083368) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854107422429315212) (lf 846770197829599244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 1044942878306795588) (lf 132507192058063) (lf 132507192058063)) (lf 3228003))) (node (node (node (lf 13221568645) (lf 131954482479148) (lf 13221568645) (lf 13221568645)) (node (lf 1089970077883973778) (lf 9372062981116543303732) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16510501062) (lf 9932570644) (lf 16510501062) (lf 16510501062)) (lf 8523817079)) (node (node (lf 3288457229) (lf 1117005970372755534) (lf 3288457229) (lf 3288457229)) (node (lf 140200686117047) (lf 1144052856703139964) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852630117) (lf 792723698129174564) (lf 7852630117) (lf 7852630117)) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 131954281152540) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 720652915320127496) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 1062946276330897456) (lf 7315742763) (lf 7315742763)) (lf 3473723)) (node (node (lf 876587) (lf 1116992771199516716) (lf 876587) (lf 876587)) (node (lf 1071970524325265550) (lf 97865930522636) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856716849) (lf 127557308317776) (lf 62129856716849) (lf 62129856716849)) (lf 3457393))) (node (node (node (lf 1122313) (lf 1144013272338382900) (lf 1122313) (lf 1122313)) (node (lf 134702859460787) (lf 8855364996966898057270) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056403) (lf 103365234393126) (lf 2056403) (lf 2056403)) (lf 2039929)) (node (node (lf 3422724115) (lf 1117024659922944112) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 9298113888429124780108) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1062952877159186468) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 1026913085091496068) (lf 1008922871206674460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 12617580552) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 8707908134668730171440) (lf 62129722466349) (lf 62129722466349)) (lf 3342667)) (node (node (lf 11068262641749675245580) (lf 927853678659469356) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 134149814779916) (lf 6510223437) (lf 6510223437)) (lf 132507057660081) (lf 3441021))) (node (node (node (lf 5033517067) (lf 112163072270412) (lf 5033517067) (lf 5033517067)) (node (lf 34638441930791) (lf 1008916280579457096) (lf 34638441930791) (lf 34638441930791)) (node (lf 1585320401457315920) (lf 1071953479075741744) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1024123)) (node (node (lf 14295670933) (lf 98959536521244) (lf 14295670933) (lf 14295670933)) (node (lf 117111747289221) (lf 9150666047623862812768) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 6567833617236861780010) (lf 66528037642281) (lf 66528037642281)) (lf 3293461)) (node (node (lf 57727112241189) (lf 918826688060948520) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1044923083876270092) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 127555295051826) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3359063)) (node (node (lf 7449600039) (lf 1117024657037197356) (lf 7449600039) (lf 7449600039)) (node (lf 8855446076609906966728) (lf 738678309751390228) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 68727329415253) (lf 12886237212))))))
set_option maxRecDepth 524288 in
private def p27164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cbe31f8e8c9cff11dc2248e7e9e5b1f7439e477f8fd21dfc21b4f2b8ca6195c2594f278fa23c9a794c3fd090d3c9e3c884829e4b1fbc3b7c7c10edd25ee4bd813712f93c8e227811e9e431a2c3644f1f8c5a11cc3564f1d814e3c6e04c8b849e3302645c04f1786ba0eda78ac2a705ad3c4e22484829e2311dc3208685056e25fe35c8eb3090525ee476897d12fe2624160897b1e1f0ad464d4ecf9cde3b3a4bfc97b1e1e260c73789870cf625fc3f487e71de525fe737898712f2261438187d9022a047c08e8699013203a42fc860112fd3c3e23d8979130a1124241878d0fd21f9c15d847b12f2261432086850d713c361178dde9e1703fc213447f888e0f8c23f4f09886a0cc2783c46d07f6121a782c51d1e0212ca781c30b06613bce23d86471de53c062b6868f0d513bfe268815c9ccb39943f34efd857a3bec02981329df70af475c8e61022e008a778c44707ca12024bcc9790ce219444bd863d12fa23b4778898908f604dc08680e90d0a0adc08a86b90fce1fa4381811c9df311b42454ef788e6109a77ac58d0b9939262078e489de70aec35c47358fa21cd2771c64f0c9612ca4bfcee312fd3bc64bc8eef8c9a19c2776c5a1076d3bae160812f08ce1b22774c3b30b553b9e349869109653b9620986910bed3b8e4c08ee1881e11c42134edf881e109a76ec2f508453b6e048811e9db3156c34f4ed7881e108a76ac7970f293b4e07182389da3045408e4ecf855a3262766c4cf1b7139f628e8e7c8f8f138c26587c69d97029c04c8bd092f325e44be4ec9845e35ea763c6150c4a12ca762c64d0c2218743458ebc92f304dc4bc470788161c1a761c78f1d831f743ed8ebf8cfe1a624bcc97919313af63638ebb8b3216742594eb9857a04ba75bc5290ce93ad674487749d671e34758c7e90fcd3abe23a85770d5d25e64bc89810c3e189c1574ead88d6122a755c58d0d753aa63238e8c9d4f0c541a74ea59bea1a62751c7dd0fb53a863ef8e93083d3a763c78dd892f33a444bc8983027639bc74e4e9f8ef61e5c3f186989d3b043413582ae9d370ccc74cc7751d0f1f743aa497991da102c2fc84411d0e107c07789790c42261c74bc67f0d3237d46ec4e8788823a1c4c487750fba1e3c23d84829d2b03a47414e938fa21dda747c40b1d1d3a46156862105513a3e220841f1bfa3762746c47b0cf6399c35c8e8b8fb63a263ee87ea9d0f193474389870c421a8415482c10d913a1e34a82ad055e3a161358e828e0f107c3bb87d10e0e0472741c13702193a0627186c69cff1a642418df59bea1f6a73ec64d0a2212cc34985990d8d39ee20786230a9212ca73cc5f90d3139de308861d096539d632886709ce737dc08e4e718fba1c12737c46f091539b63ca87970fa539ae32c82869cd319343644e678cf61a62732c7e90e050d9e1b384689cc7189c3384e61823204ba0aac03702a9397e23882f50849397604285ae89df13c4277843e9cb7196436444ad895a128c02a81709cb3132c29941c78a8e02140e34e3789d238da72bc6a509a6160a72ac4ed0b51394e04684688157134c35640a7814e002405543a189da15341d081749ca3151c0e14265829a0992727c4d90c65393627481a71c51392e27185a884cb038c1328e169c9311ac2134e478a5e19ca722c08b0389390e16d837705e51d463c587508acb16d42b24e418632008a71fc07d013d38f616d841905e1159629c85649c77133429a4e398092108408047c78ba214d22a5c0490a951b7e36f87c68f4f1f243d34e3780b205d2368c6d1000938d626b857c9c671f243d84e3185b6131420c82f29c5f051c023826702c50e0e1c7838308d11cbe3ea872e9c5b118c1ce4e2b8db61f12359c4970f5a1f543cd46ab8d561164359430985c20c223a7c05d087d1b5e06f874f0dae1bf40794e2980b205c23cfc1470f3d38560a38e148f6b1b7c3da47198faa1c62713c7ad0acd1516171805b076a13ac18f45438a861514234423d828e136c2f88163001608f2711c19f028e389c0af84990936388a713c007001205c425181c49c4b0b8402584dd060937fe170804b09ba0c1a37fc0f30db71b6c37f4003828a061c13e8dff000608ca711c171074300440e2439b8742115c1cd4e2186c20e72376c78b0dd9387e3758e1d8f921d3270dc147009613740af4e198f621c463e48710811f154404781c69c2f17c411f479f89b617c411f800b02c51b5636a879f092d385611c823b001612740b1458588d612222c0c581093616124cdc99f133a18044cd4e13811607262a381c89c23005c00384d9060d383e10c8211139d3836207843e9c170fb41ae83b89c1302140504337866e10fa703c54d0b5538162a485a69c0715e409a8e018232008a6ffc4e102d1152e170842109b20c222a4c54b0a9211a26fec78f0a1f1f743ba450d8a1e12442864dfb883a046c3bb87d10e0d37e608d84811bef1c146fac7dd0f1d1dc61aa83788dc31b843b84df387e237a46f8c457090d37be07f810e9bdb0c541ae83eb077137ae18a83bc9bd30c541f883b89bcf0fdc6f2c46d090d378e1ae83969bc317d411f45af8a9a07222d6c5af094616b26efc115054115e608b81348ae315c42bc84b29bbb10f46edc0750699376623b84410905375e1ef83789bab020c04384689ba7038c11e4dd1827e05526e7c0410145) (ReplayFast.packedGroup 6 0x3c1c4e380a705d20f6c04c87770fa21d943b88bd907ea27223bbc44308161d5c3bb8333083613d47dfc5f90ced3a1e1868771065e3a1c3b14299939a2714221866713a6109c14c89cf0a023f4c1f1878f0f221f743e887050fb61d5c08a867f023a1a6420c80650665361e4e989cd08ee275433d8fbf1c211cde26885348533273423b89c50886102c476865f0cce274c2d984830f1a1e3c3f487dd0e761e0c38287db055a045433f8453023a1a6434d811f01d203bc20c85f90c1214f41b789a70ace1ebc13982770fae08b470d87370542361c15a82989f7f18f43288fbf0d713f66221833106660c2c21a830d05d21adc4e489c70b0e0fbc78b4ea18d3203bc7504fd782ce33f27eac64d0ce219d430a8e7c9c2317e43384b838456087c5c148ed8cce109c47689cf055a08ac10f8d4e9707273c4e989c70b02029c2ad8099176923b64e8866713a623b47ba846b139618042368139138e272c213848f07fa029c4e2806501320ba459f8b8316fa00fc708807691db274433389d3139a11247e889cb1fa61e3c3ee87db055a19fc78488ed0d313f4e23b848291db17e447689a69fa318047e64fcf852619043324fcd8cfe39fa7e5c2b910453f2609c810c9f8f0d747e2c46d07da0e5a7e1c7dd0fb61a623e6c7cd0cc53f0607f810c9f7f0aec4da4fbd87963e3a7ddc3e30b993bfe0a38efe9f73059c6784fb782723cf27dac68f0d1a12ca358c45b08ce1ac27d9c7d10ead3ec62598e770c9619ba7d6c5731f593ebe3cc8ed10e1b1d1c3864fad8ada12ca7d5c46f1e513ea630c862b1d753e9e3f4847b0fce1ae27d2ce6d0cd13e7e3f487e71d113aae3c68e918fd21f9c6f5c6851d551f4e32887078c4219c2333c667022a37ac3e9868b0c9a1b1c7cf89cd08de19c42fc8e910c42187c30e86af134e272c2a0857f1f26379c383844313893e7e3e986670c9a045433885f90c42187c4d389cb1f263e7a3e9c9d50fa61a1423d8deb139e0fa4242878d0fd21f9c755c2b908f63aaa744c6851de51cf63238f951eaa3a2439e4deb8cce20c441a8fa51bd61f4a7d2c64d1d8a19c26f5c667084e37ac4ea4f9f88821c1a6f5c1151bd627142948f27134e3e4c08e87030fd21cec7ca89b51f3b194433a4f958d0a0adc7864f9381d203bc77b89ca9e4f188433b4deb88ee04542238ef100ca0f943c787910fba1f4438287571bd60aa44d38f4b023e1aac04c8f949bd720c441a86211ec619c433b864b09ea3c147c283328ccf199c3e9cf7713991e5614986410cd1199e4e8844908ee3e4c4ea868b084e3e644da82930c82199c27f8f270cd1199e4e88f9313aa1a2c7cc89b50c82109c149844908ee04544188835139e3e747cf89c51bd627241e984810f1e1e543ee87970e0a1f4c7cb89c70aee3abc35482a90bf2186431586671d7613d47d1c3f90bc537ae7cc89b51062109c2d083f31bd61b2c05c8223025205b47d0c21502ce31727cfc44908ee1a2c41888350a063bc43ca87910f2e1f443e987570cce3da42fc89c91e021aa42d085731e561b1a7cec44908ee045423a89c701320f7c2408f9b8f1e1f74382811e9f330b0c72d4f558d0a11ec7aa441d881610727c9cf771f262732793cf270f9d3e5e04c811e9f2b15dc4e34f939eae27426dbc2e91b6d3e4631f89d49f1f0c341984f8d8ed61bba7c5c67509ce10fa7c4c0ef0e0d3e1e077811c9f0b11d423989c705d2272a7c1c24f02391b66002878b0db13c2e3168f0a8b5f052c2d74f81813226da7bfc40b01d2107a7bec3151dd93dee73886f08ef71e5c3bd46f78e8e1bda02dc05b01751dae3f4876a9ef300e40504f7388f618fc7b941c9829607227bbc46f1eeb04e42454f738b1a173435e8f719d621eea7b7c45102393bde2078ef688670f4c23b83551ed61bbc37987e90f821dac3c983a9085e1202141c43308620a0a7b6c40b088a03bc303841e9dbb103c76e4f6b81320f2406b4e5f881e397a7b4c5030896019418683cf06613d9e02280a08f7f1f043df4f6588ea15dc3544f638c9e14443374f4b88ee187c4e5840b08823d2c6fe84809ec311d43544f4b8bf2187c7a589ca88470be42114f5f810a2eb27aec11302393d6631086ab1eb219c277bc61f1ded3c2e20784731e153d662b9856d1dc53d4623a86ae8e5b1d1c396498987e637aa4c2c20b13071fbc395c7c10e5525fe2078f0a92fb1994410cf510fb5109e2138139104125e679b866491db03fc4bf442791da25f44bc898513063d644c4844908ee120c3c787dd0fb61c142134f5b8c0639fa7acc98312f226147abc44908ee120c3c687e90fce18fc3428f5585721ae27a0c09902353cd61ae846892ff103c13b8e1b085125ee23b863f0d0a1ae43f387e90f1a3c4a411c4770cf625fa410cf41193225f44bd882110463cd27a9c0ef0c0e1c1a7a8c7dd0f993d3e38587970fc53c2633f86030d31261e784866293031964790442792f226144bd8659057e3c844c3867f0d3218044c0840f022a047407485f9084e11643644f4d9e7a04727a5c0ef083d3d26074811c9e8f102c300841e9e833d044c14f4588ee3c4c3c787dd0e0a3d0e0748ed09e8323b44bc898508ee3c4c3c787dd0e0a3cfe7688f3d81d2043279dc45b025d3ce63ee870502393cde28787cc9e6b39bc088810d055e03ec77e4f3382220434798c03b1df9)) (q (ReplayFast.packedGroup 6 0x275281fc2190b9940f633d86b6a077162c35b5039807e00e41cd4f67872e02047b350379ce21d7c08d844f06f140d61cb839b06c240ce02080a0a0633db43038978a05f0244091502d8caa08dc2fb502b889a1ada814c4b3204f0d8c2cd83b6a04b02dc0504ec19d821faa3c5c539096e14242b3878b0f49408e3b783aaa04319ec80fc63f0d6d4076287841a9d330ccc74c841aa037022c2d750198c7e1ae280bc5950d793c4618a83b88f0702d45fd4645861610e418a846913920d4c7884643861a0ea22c8c67b106620bc15988230d76191432185910a0e1e0c3d25015807e0c0a4c3c60109fa261a809c2271c1e3572808c0ad043203625a8c2271c1e2d42807c4d30af9403620e850f0f1e3f4a805c7670ef140263038dfca00f0eb479286baa00b1e3c24046e18dc21f0a801c63f200319ec35c4fff9ede1a627fec55b0b9518ee26c83048c6b18ec24e86349ff718046fec4811bfa107a7fcc68b0d953fde36c87849feb02140544ff19fe2198a7f9c04b09ba058a7f8c43506593fbe3c884809fdb3ecc3b184fd065a10d43344f7d8b423c4e34586c68c2f185c3634f118b1e0e9a782c355074d3bc629786769db317e430f8ed913a539ee21e86749ca3163415d86bc9bf30bd46fc4e43812237ee08a87ae9bf314bc1a847e9899e0c023eec6510ce51f5e18a83488fab00ec01f84248fa3015c21f47cf85fa3b5a3e4c76b0ec11f062888f048f73184c73d46d784921b5a3dbc40b1bf51ebe23b8df88f57112478847a187e63df23cec4771de1055626481548f3711dc7894797829239422b2c4b70ac91d1e0a58e5087431304721423382960e820a2c14504650bbe16d82ee85e30b6c17842f385b60bca0a9c13f02a50ea623c83a8883f102c20f441b8816106a242c47709091ae623d86b88d7711ec35d46b788f61ada35fc47b0d7d0eb623c83ac874f11e41d343ab88f20eaa0abc13f02ad1d0e3a387428e671d1c39947818f2e1e0237ac7970de91c2e3cb870a8da71f2436946fb8f921bea3c1c7d70f051d2e3eb874a8f171f5c3d747678f821d9a391c7c10e451bce3e086f2886f1f4421b47638fa21f3a3acc7dd0eb11d7e3ee87628e431f7439047458fd21d7a39dc7e90e751c9e3f487268dbb1d1436e47898e8a1eaa3a9c7450ea51d763c5875c8dcf1e2c37347398f721ce237ec7b90df9125e3ea849686b71f541ad46d18faa1b423c3c7d50f6d125e3cd84968f0b1e8424b47838f3a125a229c78908a51e063c384528ebf1e0c22947598f0a114a21bc781086d0d6e3ac835a8ebb1d741ad475b8eb60d6a36ec75f06b5001636e80048da71b4c002416989c205060a0816888ff11dc23f448188ee12027f5c1c30952070400c823e9dbb11c476e46bd88f61af2211c47308453b4e0a68ed29c6300d47184e37829238da722c14b1c8938a60a48e289cbb052c72e4e138296384a70bc14d1c2d1e7e131879e847b098c11e4de1829a37820b1c14702c505860a3816086030b84180430785c20c1a2fbc4130bed039e20a80e682bb051c0ae415f828e057a0adc14702b505ce0a4817282eb05240ba41c1829607020b8c14902e105be0a4816e82db05240b6442b881e10aa212c40f084910a6207842886070b84181430585c20c1218fc2e3063d070e0a581c2838b052c0e2423f829a08fa120c14d048108e60a682388477053411d4dd3829a374a734c68b1cd1260615f89809dcb194c77241c78296071a726c1491c99023e0a5808e9ec719c433b8f630c963c127f4c317087d3f9e2c08fe58ab632a27f1c35d07393f86294866e9fbf0b0c79d4423881e18a42114e818cae3a0230bc6290c2e3aea7eec63f0c8227544da88ed8d163e62241c56d1e550a3e213866711da0a644e6828f0905334e18a843e851f103c14789a70c4e03fc33b8429068a043a147c2430562363414789b50ca23e7421f852906760c544e78dab07a227225c1c4f506651f6e15d88228907120c4e6475784aa095c6694483938a111c23b88ed0532103c241878f0f221f743e887db0eae2e0c4d3862701fe19dc770842909ea271c173810f07ae017c1994b8391da0a64207866713a620c441a842704860ac46c6828f136a19447ce8671087e139c2fc86230c2614d434c8e7d0cf627523bac33f087d0a6614c87751b0e379c5c14ea18c163a826c3c1390fcd2e0e4e786671706109a6a8c46d07ee12223f3c3fd091d1dd633388ed13960a644e687751fba03a43f3864d1b0e17e420c8673139e109c087822b068a0d1c1f4821f1aa1361e4e684770cce274c4e584411d86120a3f3c9cd0882274c23b84830f1e1f743ed878d0fd21f9c4ea867b1b0e1a627eec9cd1d9b1104719c4771f5e120a3bbc21f0b991dd64e6866713a623b44e5877505311d362b38e330e991dd63ba80ef134e14a4220847709061e3c3ee87db106220d433b8fd50bf2399c4ea47758a52110423b84830f1e1f743ba840b1f7e107a382c0ad0132034a280c7dd0e0a3b4214cc9cb053204e428047658c163e22280c9cb084e271433388ed05321d9476689c513961d944e785010eed1da63cb87689d9b274c2fc89cf138a122c708867708da193c4e385810a6a156c1748ecc9d43102c7504fdb8ef61f8a3bbc9cf138a272c4e98835091611b44e385810ab60ba46518ca7193a1334180476580ca) (ReplayFast.packedGroup 6 0x3ecc7f84833851e27344e780051cbe3bc44e383dd1db21f8c417ced50909120e2b984828eff0d543a24705808a0c0a302c52b1e4d17f602284d9060d0e061868f0486b314ac33a4063860e13541ce4005800a03a44e689cb088237643c78e710a1e1074031841e820701640ba40618cc2322a002c005070227144e689cb1bb21e343cc876b0dee0f94081806105ce3e1417489c70aee378c4e4830d06ae0e7c0488dfb20910d5e1a9830f816a0ea2031c4191da2240a030c9cb139a11041c089c5000a37643c7850f0f223ecc1f281030e0a27443af8833105e107420d86050bfa1dfc199832d00c60184185830d061e27245aa89c7120603ac04c8dd706b20d5c7fb4b55800a15dc23a83ef06ba378c1dc839d008a40923bfc9cb139a11041c089c5000a37643c7850f0f223ecc1f281030e0a274420d86610efe271c48180a701322f1a3bfc9cb139a11041c089c5000a37643c7850f0f223ecc1f281030e0a274420d86610aee11d46fd832f06160c344e483ef06ba378c5aa83b9073a00fc81247058e0a1dfc17382e91f0a271c2bb8de313920c341988dfb80be043a6f1c3ef1bc51dfe199877f00ca14ac213470589ea3c9c4d38fbf0e0a107a3bfcf27134e1074382cf931205164624b8e26820727344e58dd913a6040c4e886011d850c8e29e8744820727341c089c5000a0f944e58dd90f321bdc3c88fb30f1e143c3c68eb10b66110423b8831106a197c14c81770a56240c087805f00d201bc17689d50cf6040c7ec841b1bf612e42c889c70e0a380a176c64d0ce9040e1f28dd90f223ecc3c68eb10b6611dc33d8fd90cf60bac176865f07ca37643cc86f70f1a3ac43c78441081611dc4198831105e20d419185911c0602b406980931f8617e4339863d0ca21dfc35b89b5020a040c26f86d10f46141a6fdc41b065e17e41858435061a19cc4e4864d07de0d741db89d50b0e40f214cc28f1205001600289cd070227144e783e3106220d423f87990dee043448182990222017c034803b202204b408c80e100451ace359856896a31a2c2e4c64d0d8d02be02f8108800b27341c089c5139e0f8c4e5844109021e343c787931d62143c3df800501d2107420f82e90bf2271c6fd89d11f2213f47c28b5106ba02bc4ea863f0b1a1adc2e486790aaa1aa2057d0610d1602bc1df900d025210ec36740af887a10e40574b51939a272c1c089c5139e00146fd89d107c6110424084fd020e1e4c3df878d0ed6101c4e48b51061a163c5e94dfb93960e044e289cd0882273c1f184810f1e143c00280e9083a0ba44e3841f0bf2041c3c987bf0f321bdc3c88fb30f1a3ac43b58eef13aa37ec1ae858d1c1e40447814e0f87c60ca481f4dfb939a27144e783e3080e27245a8830d0b1e0ca45e9c3ad01861732002c9cd070227144e783e31396110424087930f7e1e6437b87911f66043c02f8bd3000a274427e833106160c344e4835d202241041df4005821e00145e9c903053201bc4e68381138a273c1f189cb138e1024053830305d202645e9400592060a64087806900de017c00289cd070227144e783e31396110424087930f7e1e6437b87911f6620c441a847520260d748088e03024e37ec1df8e0f0b0e036c2e580910aaa0e7c18384990936187477785a8a02727341c089c5139e0f8c2039012a01b1a2c234812520c20efa057c6cf024e11a2002c903053227341c089c5139e0f8c4e5844109021e6437b878f1ce21e3423b8833106220bc41a89d3021e017c0378069201a404470182b31c1e036406d80af0162025404c80048dbb191c80040058e76102c33f81151da20a8c3a280eb037e1b74002500d9f2227344e789d3070227141f189cb088212043c88fb30f1e3a8c186833109ea3efc75f4f91939a274c4e58fd113a13d7629284b29bf710f4185843906360cc423484f50d1e39dc33949879f661d8c4c343818702240c14c89cd139611047a580e91eba271c04c83df1bf53dfe26e83089ebb14b403a844107f20d44173900c9e9701d40874e018a5a01d479386771d6e269c21e8f4b07820d3a322c76f0f25149e173834c8703272c4818299139a11047e9878f1ce201d408780e90702146e4e381238132048a1c0c9cd0882273c83289d11fa61e3c28780751eda269c7bf810f01d21074173841f0bf203ec07b83e91ce21e34758876b106220d423a852707d627247c88645069a146c1c08f5d1c010e0623a83810d51380623a8469082615c4817839e8c8b20c441a83191c0219127c8c68b1f2240ea293c075106220d41a5835106320c5c29380231f6a0464322506580ea11047e9878f0a1e41927bfc075139a11044e98fd30f1e143c83389d10c023dfa834c0e9021d419e03a89cd088241962978fbf1eff3dfc087506389ea198a830c587207d417e758876b0cf6162c35b8435075941762a0857ea06b11cc2bb83f91cbe0bd481a5037813240da82dc2c3025d3a6e1748e9b083925e64bc841ea0b3011418250579fb61a5a811d0230fdd37e61fc8df8a0ab089c0dc4f1187e63c42829c52b0ced414632c82c3050d413e231839ea09b188c17c8ed6a097196416186cea09302d406950478ece1c22822c52f0a4a0c12821cfb508d13c0e8218e89136a1944339843f09ea3c0a821c9cf087610e433983bf09ea41062c38e0f0b9940ee33c868b2076))) (q (q (ReplayFast.packedGroup 6 0x344a837c1c120d141b638886eaa0d7158434d4d13856a06ec689497d8c0625f2834d06920da41ac681506d8396075c5cf506b83a22eba834ccc1196a07345c75067808e419626d8162a0c713f47b94eb38d7a3acc240433b867610fa830c4e709ca10fa7c2c4cd1f09417e6d98d7b049a338a7d3cfa70901415626b8162a0930ba420e50419fb6399a81fced509011996332903b9cda120281bc00903891ebe17487aea06b0fd42464e27810a389a4bec97d1e1140be18a83f3069d40961f484849e073c0c1a45013822a047a808c099201b0ba45ea500b8aee378a7ffc6511d6d3e9e7d3878c9fe304747f7c70b0e813a767388e9c8e6711d42bb839684b31df439982589fdb18043324fdd8c7e37643c68fd99d623d527e1c52906913efe33f85f91f853e4e7558dd89f23010c0504ef584323bd27c2c4cb0d553dbe33d8ea09c6b151c71a4f37810a0712791c3ef07753c162ee86769e0700fc1844ef38dee0362778c0b507591f6e32387da9db319ec7794e798086058a721c63f1ea9389e24d81c49c031e143a882ee9bf314bc33a4def9d1224526aac55b120d27560af800702e127460c68d42939f1d4c38b45a59aaa106461645a38b4a168c25949cd9dbe3b5c35480fd1397135418249c78046271608c80b70259269e2c5867b1d62417c35d80ad056604ca481c0990ab62f3241ac31f087d0d5e1748db8800b00141ab848b08da271c78e89029063106c805837c8f5f1dc4805841a8e873cdc331466b85d22df2333c05301750d5e09c800485331364180428f8542048e3a187e4800b0a3c00289cd106220d41ab812308e60a644e989d10892199c4e289030cd603a407c80fd0222017c034802307ca3f4c3cc86f7134e272c3d780d3022602b409649cb812202644e3857713930d841cf49a7939a240c41a8831000a0a3c09189d313a211241ab81111fa61e447d9878f0cce27141f2866b01d20b9c81b89c705fa269a333c29906ae375a2f7ced51fa5146e2f7863286af27344e789c507ca19ac48189cd139e27142238fd30f1e39c4074851b000a048c33586670842273448189cf138a111c7e9878d0ed603a4239828f0aee378c4e4830d06ae390c1cf4667939a273c4e283e5000a048c2398ed705ce273448189cf138a111c7e9878f0cd603a43339037138d199e1478123000a19ac07e89cf08e63b5c4ea88351062240c33382fd1bde14544e54def800a048c785866b01fa11cc76b82fd02c60a3c4e789d51206041c333840f106220d40da84ef139527562bb85730609274e239861f1ec5273e3358107000a03f407481231206199c4e68f0b051e108c2968e0102c627440dc8449041a3f4c81a878f0f32271c37b83df013240dc06b82e7016a0d441f989c88cd72734091800508e63bdc2128edf13a213642248fd30f223ecc335810f134f271417389030cce0014239828f139a017c037830507ca15dc197830b061a27241f7835d073a0ee4419c081014119ae09189031e96199a091c005139a274c09189c5088e3f4c3c78e710cd62744481883301d203fc4d38f6f1eb520ce4e98123138a27342238fd312061e3c751875f1ce200141f28ebf0bf23b8421489c705ce026479183788cd7273409189c5088e3f4c3c78ea305320a3c29582ed13aa19ec73c867682470a644e6800500ea048c4e884491fa61e3c73889031bde269c7ad90691edd048e14c8075051e14b44e680051bf2240c4e3810f01d2048c738878f090a3adc1e0832d887a0d3a147c9cd12060a3c33389cf106627442248fd30f221d8c7d9832d0bf219ac6eb89c507c613f433184350662383e02f81109baf01d4088466b8cd6041c00280fd051e3c2c196862902c617e448189cd106627442248fd30f221d8c33390551fba418a196c9cd051e0014239866b01d2240c41989d108923f4c3c78ed7065a273c4e383dd05ce40da4dac315076d0cb6002828f08e63b5c173866b120627344e7883313a211247e987911f66199c07e8f0b134e103c76e82fd138a058c1f184fd1fda0ccc196829100be0c2c4da843f0cb614c482a4833939a00143358903051e199c07e8f0b134e11cc4e7861f1dde3b5c4ea8833138a11fc3c6873b1bae411433986511f2a26d26ebc005051e11cc30f8ed7106220d417e86710c96193c5aac57113973ed43544833800a0a3c239861f1dae0b9c3358903139a03a44e782f5138e0f7424290370f1d19ae002828f08e6273c4e68ef7084a3b7c4e882e70bf2112433589c507c613f44e58fee8cd727344e7828f000a3bdc4e8844908e63b7c2fc8f0b134e397c4e383dd09021e443b1866b1e96109a335c4ff052a19aa147c9cf000a27344e9883301d203fc07e8903134e0ac41478dd713a22d544e2847f0f1e39c47518e0f0bf23ffa707cd8d0cee36cc292825302c6338a6ebc4490c063f4c3c78e711d463ffa5aac52f1de219d42108ddc906727344e789d3000a20cc4e884491fa61e443b18fb316aa27141f184fd1bae11c477084250bf20b9c7f84b55920627344e789d3106627442248fd30f1e3a8c3af80051cbe271c1ee855b16aa17e434f4dfb889a0dea5aace5f138e10a4173809906f920ce48189cd139e274c0028833138a0f8c5aa8dd7938e16042ad84091b852d562388ee1084a188c31382ff134e0ac40b18c451b1a094467149cb8ec6) (ReplayFast.packedGroup 6 0x954877475d85be1d721adc2df06b51d6e16f875a90bb0a9c42e429f89b20a7a81dc46d207535ce01e8d72a0f3022c0e04155827e05521d0c0330741419e2f984a9094a16ac2fa86ce877b04ec83c426d84da419a18ec3bd07760c7484d503f88fe0f8c3c987bf0b9d233609e8eac87970d541e548b988220b8c326843e90bb18843554837906e211c45c855f11c9214e46688530c022172466c6070c06233274fd03f0fc522de2208e9e907f191c8694837906e156c2b0883e906f22dc2ae88369f8b0b841728fc4a2ab11ac76b505785c212bc24f84251dae03fc3194dbd8c02415a1a6c075069936ee6dd8d570b7236f28a9c63f212145466068c3d048a304a8a7c5a9077d45360d5815e869b0b84171834ca17f42fc69241b7844214ac0db514ba296346c0ec8d00a297072c0e98d3e9bb70b84171852d1bb5452620882e3228f196421f473387de0b841728732a28b0b8417284750aee0e7a8a1cbad1786073c5ce514185ca0b8c7764fc385c20b8c7e1513f9f3643ca89ec1ad223d44ee20882e32273194421f5137857e39aa89ac6211ddd415e82b841e9ffb0f847fe513387e61f5a210c46b08490a7e2108306853b0a7c228829c9ebb14647ae5131843a44be2ae85ca9ff711247fd512d951a0f6c53f49d589d2067c26889d4a25705d40da5129957a165454e51238382070c0049122a24f052c0e284ab0045449602190bca247126c0af5121810a070288fc4d1223b010c0af511b89d205ba88cc4d1035e445e01e815ea22306a48885115894615fa115c5dd0455444e1a38076a22313a402a8172a21f13b40b7510d80b205b2885c5390acd442601d8076a20f01540b8510580aa05b2881c055220313a40b850ff888e29f287ec1a521f701542768170828301440a050f9871a420a87bc5bd21eb137c28450d18c4e4342879c4410901208e323844110451c763c4871ca1e313b471450ef84a23382876c02b1ba143ae02e8059077143a626190e71c3338642b3509389be12f484990e69dd3150427685d31dd1439e0188dd0a1cb0d0c71244918922124c2b350e38ea61ba2870c5950d750f2e18683cb0751437e09e810ca14f00e485350d9a1b22b1c1e58ad8a1bb09441238cbca1b7436c12882471999436e66a824b1ae12b061ee8ac0879b0f1c1e68ac495830f441f18ac0a1b30f141eb8acaa1af11cc30f8ed68b3f167c18d83b6a08711d482150d5868a133c01f8306a1a303fc77090d1085120c62218830811303840448022885f111c24043a78fde1fc43b78ed5074e10bc24050d3888e0f8c7d34cc1975e33040ee8d4aa1a31944339810f060b00fc26783450609433e2a384d70afd43363df8792a19702645df50c9801a006c05050c789aa136435548f5928e13fc47a50c591f613f447a50c39a9e338c0eb8bd0a183002c0515005a00a338a85fccdd03a22f2a6ccc27701c6090265acd99196a2e7c0e98b8e996b075465a4d99979a337c0e88d269a43040408740a9803a003c0544bc99b3234840ea8bc8a17b135c0af4dfd888237f27c0cf81120142ee37b8798a14304dc097427b84f604dc169503b87da121a802cbd103a234a27d2c13d1cdd3e2626d815c996b077465a4d3b8086056a616cd3b1a86092412382451ada30b48338cc69e7304547c44f219ce240126eac147029632ea13dc13704f533a665c8ce9039e3312638cb9319d2076c6624c61998e2e540ed8cea935f32a40ea8c7a934b0a6c63d427b84f61a2c3658573105b06ec63d482b9a3e091465d4669a07619a22b9c54d03850a560378069004509ee4d789811e4239bc34586cb054e428413d89bb0892240408a882b105a2694329863d18c2109c14a8c71137a3aec2b98f53137131c622484ff1f4a3f4a630c901022a0b542248221137a0fa42408c8d0f1e091c79c427b85aa323413d827d0526318421381a5022126be85082a71cd2260463889bf045e26ba638ce69054e26048508dd51cc208bc6384dd5942239840e081bb18da09141248247189a31e48338c009ae706ac0ad4cb1996235cc69b81cb199935ce0e781d31979333e00c81009963345467f81d9196130be6ea8617014130366178d73199e09546064d7384a6094461a4c2f9ae630bc12b8cc8a17342e45c581cb175542864c082a72142321a85cc1d1039a32f2414c829012e1fe285bcb9b19fe075c65850b589ae0572859c0410201040e2768102a16326c47e94629837634a22b9c4730ae618a43544c71935e070415a81bb18e142be296902ea15b0f7424050ab817202dc01150a9808a429e04080a2a14b17ac1d985e4a147011c0258424945f129c25585aa93633e7c3c644838d5e120c35649a9936215742ad89a8936328bc2af89b0a14308ec2fa85f30d91427e00380a2a13b13bc0ba509b86ca008a632c1e918c9185e02080450849120e34584830c2d42660219054a12f020405d50959aba03245ec50938a121e2438b50918d0a3e9a847c4a90c6d42363238822a117045c0975089939e0bba073c11701cd421e11d85f50be21ab212ccf6d01de08bc12c50858dce1ea2841c3b3080942061e2907f86aa0eaa83ec2111a9d40c62229030a0f7190431f8932a0f3122c22d82c1025d41de2ad867f0d3541d6254857e90630ba441850738c063f3274fc6011d3e107a838cbdf1ada075c6764d13845e)) (q (ReplayFast.packedGroup 6 0x415c737885508921fe47e9878f1ce220a408d516f81fa45ba92ec5f104753c8604c8f212025496e1e9848499bf002405d4cc19982337a92cc1bb1a212b2e1e98acaa4af06ec1178d10a4ab08bc0a88ccaa4a71124240502b8ed63ac481551d78e061f647688ebf01d2475a928c2bd05a5493e0b3820aa3b3193c32584b31cee4762926c5a116a1492e12d923d047e006472c5223831e439a607cc0f049e335a660d2231982075c5e6522383ba07645d74cdf99be488c660524989de20d22a7c54f0385491e09b81108faf0fac3eb4f8d87be12123bfc4790efd0eae1aa83c9016a0eac7c68f6a9897312c6ca825119d9491620784130c71490e162923ea4831964367502b875a0eac21a902aa47f04e4099523d801600240e284a9047d48ee01384b706ee48e619482eea46f20bc7285235a43229fc1f38aaca46719341ac497d889225f2918c111059e01540d28170a45f04dc08880711df93c660538f18a45b2194915c6511a993b1676291d48a47148c28b8ee68f9f188c3e7441b8882106a824c44320912f4e1ea8bd2985f103c61749878886261a4e6c473139930b61218c2c9d33110c74c4e8787863a1a565c3e907ca2b2a2a9c35f0aa53b0e7618fd2a453187c76e52278be218e2912d0d5007e0c1c26c8672a447076c5c742fda0ca0bf40b1522185ca0b841cf4ff78cf61a6a27cc4f91fed487e2948350905f20bc3f847858bfe18243c251d98a3a19da28fc993043e4762289c51f0a25487610a80d88a27144c259521b8b423c8a90cc3e507d22a0290bc4eb0b5548561cf839b06ba101a909ccbb19d607545ca5211893e12bc31b520f8aee0fe41cb520d8fa201da137c14d04dd482e035810ea4130d741dd4df59bea1a6a8e3c35d238e0efa903c67f240b157434d520387d20f4c52f5201844e2ca28ffc52d06913c8e1ae8f2285ff0bfc21251fd8e961e928fdc2191ff90cc60328330a3f30d741f589b4a3ef196415f86cc9ddb0d741f78eeca3eb0d743d051f389fa40fa8f5d1eb0fd51d0e3a1841e9ee7085c7b9431b863610fa8eccaa523b2264a8f8c4ff0f2947be3458eae9f531a2c8ea8fa90d8d47b6074811a8e5b1cb43cc51eb9e5a0a8a8f4cc5902f2319a8f3c02b0986055a14fc049053d47960ee8c7ca3c713741834fbb89fa3eea8f0c04702b5477e31e843e809b03f402651dd9e923b7a8edc14d02920a328ecc4ff0b99475e2fc8e48a3ab1a2c7b249a5934a321a801d0031d6a3d1a8e9c7e31daa1e6a8e8c555228607540ed8d008413163c104461b8c3640b27f6c4451fd920864108ebe8f6f026417487b69ccb399476851cf8056055a4b0c96112960ba44ab406380c60e628e6c06f01f604228cfc09d023d26f60b38c668dff037c37f42fd85fa10aa3c0c7810e811f5623580ff22de467a1fdc46d07f61222398c5610ab626f237fc6ff0e611b862c786e08c2f02443f1870b20250bee04b811e809b0bec3ea8617214601328e5c55b01320f8408f916b8e121c343b387e522d50e061e18380a39303a47a351c7887211a28e2c3ed0911470e17e91548a3718d423184590a360bf426983968ccb112433246e18b9a1b841d643af875e10fa727c4251c9e3b7a8e0cf4f023d46fe3df87e08a4f0c2c29351bd8e1a1dca8ddc2e923750ea61aa83a8a377111420d51b997722d4c05e8beea15f01d485751b78cb63fa28dac62b0c3212ca8d9c98304113a067408530a3630fc424351af87921dc21d4c3c9075139061718e409e070f6c1bc4ea787e20c547818ea6a2cb0d548b251ad8c021a628d5c4a1096218ca147c28f1d7d197625384af0cba23d28d4d0610a61453e25382e309560b948a751a7a20e04424bcc44512f1465e0d59196a18f0a2c1428655047d3dfe0258f7e9b6f13f46db4301a18e0c028d2c04720a936666cc8270a347038c11f519d89fa46728d0c4ef02dd467e724863b08411f2e3e58eb11ca141d624e9074a33b08647b94f47888a3d1a8cdc49b095218ca72dc2bf1cb5466624d84a90c6146063209180a32f136c88e5195836645dc0dc5193848a30ca8c8c6590d9945e62f89178874f16541d386bca31f165405a907ea31b0c641a7518b89b605828c4c3151c19461e0dd8d0ca30b02d45fe518385723e9a835c67f20d50dee2b0809b06f5460631f8a72a2ff21dc43c8022a2fb19ec7d3517b8e7606ec152436d9d46143c222860108360db48b2517989b618ca34bc3bb077e0c54204436d86da1a5a8bbc05502e945d61ef8480a11f126c847426f828e09ba8b9c1bb054545c60ac8276a2df1f54085516d87c2163c8b686e11ff945b62c7907e9d4f0fc4753516b9bf61a6a28ac5150a423b9a8b4c6410c7e294a862d0c50c06180450c50c59442181c5544e59838a126c0b148f585c6104421f450391ea140c8624d2d9cb2132c88a4ce999d234b40ec81cb1a5d34b66b381d31a152ede5db841916d9341e68381db039a34b2683cd5303aa341a6a6c14d02920a22613cd451a9a1064613516780a600e403b42a18fd63cb4150516588161d628b1c8091016008a8b0c7fd0ff6008a8afc3d909fa3a6a746c63f0c063a328aec63f0b16456e35e8f2520fd36f62228dbca2b318fc3008e8ca2af0fc424450e983ba43a2804c44920113a6e2218e9aa1df151c2bf50d9958243621e6c3d1079939463238e50a137) (ReplayFast.packedGroup 6 0x1d124c7c467025924b63c788799ce221de08a8f96906311cc23447d582723ab2398cdd901de3eba229c7031ce23ac43c786b908623f4a1b6ca4d0a02299c09e836d14aa114c3ea848908da296c1ed873088a7114c53791d314e629342808a671f4a29c433d887710f2283c3018e670fb23ac452f47d58a02299c1e0873114b611b42298a6f149a3e9453892c723a629cc526850114ce3e94538845314de19ec3ea82b31d8240623eac50114ce21dc43c8fde8e630db452a845314de29342808a671f4a29c44968369013220c43ea8a630c021cc2418d1d314e629342808a671f4a29c42298a6f125a4b444c7436d949a1404533813d1aa2296c8e98a731f4a29c42298a6f0cf64b4423d887710f220c42c28a6306da1fac52fd01905663f7a418ca4d0a02299c09e8d5114b6474c2298a6f230229cc7d28a710cf60f041f88a5f06aa408a229d1d314e629342808a671f4a29c433d892d027a4b4423d8ead14c638ac247840b08da296c04c883114aa0fc452f835508a61c348f6810c906324b42808a67149a38ac2368a5b013204f424783c11d5a298c7d28a711d3617e4398c73110613a6e33b84f51d35263e50786032382399a3eac13d0fa91ebe7a781208d7f112c30087ae8a031404526892d0d7e39c496881371e991afe3c78137025a045c08c887710f21e7452a810d022249fc01d80228a0329348e98a73015a1404378878f0fd61e7452a8137248e49fc086805f00ea00ec34282b9131e085406c83df2406296c05b91f9062a45fc2c3841523be1afa74ace951da1140609b8f3d0a0224b2968c11512594b3e08990a0a59b00f408452cb8d0a3d54962c2b90fd63cb48b951d3949a04dc160926d077a499c0978a7114ce29bc22d91d325894b2631b8484a58b3afc78485f90c024b1450752c78bf21804962c97f14c54b0e2fc8e66a5830b1c68650178572405a95fc3b30b594af621f833f02214aee0a68149050948e625d9238a57311c417a8396a56f36c469492b583ee33f2913c6511f3a19c42669226a5670854927420b842e163c10552b181ee0432957c8b911513a6e086811101d2017c74d477789fe1dda00dc2451b01005600a801b0175473e209823e8dc302d437048eb843e2a3a10dc21b043a265a429c85311d5387e70f809ea18b43146274caf83aa32ba862cc6903a22de218fd0c515762a9c3058a1e80af0cf402b831e898f131c8e748eb9196216c30588eaa42f10fc2a49216a2730444086803b0ca2122c1ac87e708aa4832363c54f0ae61b1a299d1390a654ab63008ebf1fb63d1a7f7c0971fdd4aae6c68ce302f633f2954c5d925094a9e03a92469b1704640964c399b6619846d6475798721d5c6c552a5835a3bfa6f0c2bf0cb239ac6f086c8a5470f6c1748e988b37166c4da52a18c9a04e4245845508b2116c21f85c90a8a04b294fc139091d12e601484b906521064178929da3fa142a94dc4c303ba439a811c595016a408c35b52998ca20a1a8e2c46d23894a5e0748e72a52b0434088803b02013a2e7459076a5270b04948c137251a4282947c44707ae3a7c8354fcb889218fc7e5528d9b7e04ca945c6511cea04f486f8e2b091e19d4088826508aa0cec2669061051206a429a42a18d0a0adc11782a11d114a0e15f8d9aa2e704548b9523f8cfe45ca6efc67f1bbd363e6c782c71a8539f67cc86911cfa3e7213acebf01d208b42fc82749fbf04e4941923e80b704e432c82c320b63f7c91f8e6108c2122421f83b100b54a2602e8170a50f045415152859cfa1a442e452839b7e04ba4bec64112f94a065948cd2851f19fc14746ad8cfe08bc14744e58d5a19dc33884e51f6949fe0358110a4fb36bc67181d31a5149ee1178d188aeb15d42594e0185b63802366c64d0d99323e2748e2898ff0dc419382ee98cb323c14d8c6e97cb2f9463f8c6517cd2f965f281f1040231725f2cbe503d62f8293cc0a119c3020c0964ccb8022002403b4c3198623044670824f199530c693c8c31049a310a93cc257049635e293bc5b9221549d62db910aa4e7037c07941458bda05120abc4bd02ad125613e8494869742a4853834a9937326464d82c7190149c6920926f88ce04d2720ce41004601ac1a5526d858209ea935c0e921bd3fbe7f78120a4d3129411f4e2b827a122a4d2c9a51935183e06f84190bda03cc715860e986f30dc128824b1ae930de61f8245186d49961258c86a4bf2d7c1948da2a2bb0d8c1df50bb8026006405d4a2f820613b451785ad0b563e6424d8ee6878f0f1c8ae4e6d86ee43a2477c58b205519a62248668909739c43c78484909323bc3b191f08cc73e3431bd0bb01ad125638c872f028212540a24281a4ce499492f8137058204bc140884b109236fa140c2c1026e499c93286372116497c11c8281193511fe22484fd08fe39b43315267826e19347755265a4ca04dc160812f10b236fa932c8b910b536fe088810d00a600ec044428198ce0a046434b3d807a0586268816096773cb414e4b2b882a103c080463780b2497c0ba8e3709321294277840f0c6e2cec59586611679358e6df8d630b7635726dfc5bf0b7a36fa92fc1371d720af408c81170266431c0a4805924be49840118e8300760442931c6850572434a930c00f0202043292fc137057a04cc75c8117218e01640a4811308b604348b780e91df6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c62d866109c2328428584b916ee1e946008043072100d611e8c4d000631cc26080f30642013c0bb855518fa31a4901804324fe31e473c84d118ea170c330850d0f4a1d2c01a8c0105b601d45a34035806a38f2027c2f104ce00d4600400381e60c8411e8c4d09ba012c70d816302ee090c636804f168e446438e81a118ea31a462d84b70b8613842848c6f0f4649fc12d87190e5e31e463585ed0005013e636823d189a012c0278c7924fe31ba027c23d189a012c26e8e1b02ee03cc190855501ea316c0cf81a318fa31a463a92030b861984637850d1c5e1ea460086e70052013a07ac23d189a012c26e81630486386c0bb80f30642014407a8c010052019c37182fd18d6096c63742fd81be125207ac23d189a137430740f3847a313407a8b4701e60bf40bb819f18b631b41d084b518e5183e7178c6e896b012c26e8163096a0c1c712860d88e225fa25ac243009613741838417053e098c6008c6b0052037c93984950df10e86079823d189a0bf40d68c75033e316c27080f5096e05dc2aa8c6f168e0ca401682e718da0bc40128c79021219840238d2d0a162ddc3d283918e960b6a178c26704d2300463c82f11c790bf611e8c4d05fa011c0ad826718dd0bf607a810885e309a463c841904b631ac36b8c6c81e703d411e8c4d0aaa31f4901804318de03cc0ad8267021103ce11e8c4d0aaa31f4901804318d231bc93f8c79097e03d45a3817701e638bc13384d109ba31d463983290b860b6c3a887a925b6143216dc02d06520bc491c841706d2040400c8dce81e705dc11e8c4d0aaa31f4901804318de49fc63c84bf01ea2d1c600802905b631cc71291e30722105c17e824304b631ac63680df0bda03cc37c8701092a1b7c62d860d03464b5a16dc02902ee08f4626855518fa480c0218c6f24fe31e420c82db0ea61ba463686d7009e31ac194825b18ea134473c42db805208f4626855518fa480c0218c6f24fe31e425f8e3d1c620ca42b08c7509a2058c121825b0c1e31aa07ac23d189a155401e80f518fa31a49018c6f0742068462d81e905b50e8601e927f18f2386c0ad8c7304b6099c6358c0118da00d420c86d71c620da496340f5847a313401e85551ae61c740d584db09ba31e463984b507422ddc12d826701e9131600880a0896b332c050404f80ce013c16dc83317c508f60e98c7a804b3e2413684db20ca39e40bb8025009600f425a8c7d0f8a4a940cf84c518ee301c64e92df1946318c0a1807d05b6138402880670dc61c64368814101be09e411e8c84898b07546398c7518b60ca491d80510ea61ba403344b582ee480c5c08b7d167e4a940cf84c116fe2dd419484e100a2019c37286e90e961e24177855f0a110e8664a8b7a815f106464f4061898a02bc96986db192a1f1401e9119035635cc38e927f1c36090c133825b096a01840ea8c7918e603d66008c6b18da106401986d70741018664e8ca7180e32146458061006603d23e2cb4903aa2d1a36dc0af25a6135c38e8b4a81eb10642f680df0dae183417987c5013a1b6c07a471d807a4532057c0af098b31ec0e88c58845731bc0e88c54815f4b4c6328f7f135e197c1158c951922135c057804704da46940af8c9704c205dc0cf81ad098a320c6448c5f0e3a324a115d045135e31947bf92d31a5a42148cd86770bba4a940d6822b054e16028cdc4d70d4a09a42c184a90c7142160ea865f1efe009c64e919b04d24a947c48ca325be05dc0cf84bb18c61384028850b210a019a8cdc1d5180e3dfc64e92d1194d41166328f7f25a631bc0578d2d84da38bc13384b509ae466a38ec4e104fa0ca438e49af935e135c6328f7f00be41146968c911c5e0422696d2d3135e34b426b80af008e4b6471791a502be325c649826102ee067c26283291906322462f827d09c21c760a0871d0a1534b62ee81ad1a59466e9528027008e4b640ad8177033e32840ea8ca3193a4b7c63184e10a161e943a5809b05dd328663b8c7518e6316c91d832909c24a72632cca118ca26bc822c4db193209a48224c6589b64b4c313861f02ba4a941578c950b02088417686750ca208f41628c6519054116352919b0b05328696992dd194232548228955812e026c4aa5045a5c210a470d804b208a19da970c4d7008e057c0d686769943328496952df99460ca464e4ca1819632842398edf1c5e137476b52dda5a64b6476f8473019632864d785810bbe328296cc04725b24b7464a84d702be06b46448c930cc2325a96ece2f09a2135c03052d983aa4b6463c8e2f09a231d496dc66118d9018665380611945325664a92d983aa31ba96bc66118e94b5696a8b7703962dca96ac1d7039a3132969c0a7170a32040e68c7aa5a3106404b809b12a14b1e63e80a7240549fe134906498fb31f40ed81d518d131f663b81cd18f9480e5bc8b81039e2dda4e3d1cd1bae0444086840300d203dc4e34e119bb21e3c7518e111d7d392607f8e48a3db045404b8f9b090937c61f88df11369477e3288df8939f273c0aa51d39c9a19da8c0c059017538ee3288f9d1c7619c28bfc659051540b618683cf0759401e2ca90069e9b1a1435d43a787a60e9a760c4490c7e11347d34a738e6a0a0a538c68d205929be15c917294cf189c7704a638022028a52fc46d07da0e6252dc52f069d295609d848e949b02648d74a0f822a) (ReplayFast.packedGroup 6 0xb8c8a388690f2a47c47e784f5112a0d241fc8881100217e43af8e7105c204547a08a4d01d2106421443fb869a209c219889d08220b8c1fd813911ea39bc8a3863d114a201c434888908970a4c41043fb889610cc44e8633001e12bc00e849f02720fec73788011102028c45288070792026444486310d7e18041fe8bd6910b18fc435c6850892460a3e6c6850c7e165435b4699884209b48aa43cb858649c21a6c43307962254225886b113a1044171914710d219041a68f77114a201c33f88890c02111434c8ea30f9921ae1e58633112a0f5444685a710010d3627a84fd069a21f22d3d1ed0009112e319889507aa10cc44e88a90d0a162c80f87f11daa112c929888c889718cc219889d112a22a42c58685203e1fb47d987ef0ede1efc225887d0fd612ac25385a708f2003c00e8801022a379c44080a306aa026458d875888970f5422584fd061a2d2a1e5c4330c660b8417183cb111a3ddc78386bf07fa47fa35fc801110202641e488a5113a21f435f880711110f2e219889d0c660f4c2248ddb10fa21ac4528801022a12043c6878f0ed639c405a83cb11023b6c8a2486b913a10bc3c78ea31e12213c1708ebf1fa217e44eb8888905f0b0c9378f98904b02d490e4783812e3e6a307cc3d181a09241268c0e885310a444444338c1e04dc9338021095e10cc13c82410c6612ac00e84a7002e07140ba80bb0b6202d43c18be303ee2f823c1cbf317ea09f45f5460f8c66221421992af111a0f4c280c82f1d1110ce219913b10d110ce4428433227618cc255801d094e005c43a83d30c1e140493381370b4e375c05d858f0f05183e09b860f02191b5e05d8132886722fc36b8825110a21d4319800f0042007400b924700ee3f0c1fc886b016a085421991608daf003c25380170ca23ffc73a807702e21b5c08748bf910a22fc89d8874917f04dc31984ab003a129c00b913b0a02499c2d380bb0b1e02d45f348bd8ca204348d386d71ce9221631988bd110922ee427873d11512216007801d0272200495781150d0a221445d8880910b04e489d8869255e0adc2368f071aa2122444a887d0782162c18688850fde1dbc77848bd827a38ac22d801d002e02ec09648bb88f20da41aa8f970132028c3818b130e891e0e2038782910b1a142c586ba90db0b840078021003a005c8b190d7103521461618e6890433fb43008820907326c46ec46338c662212403c46b20ad18ce3198c35118118ce3198fa5117918ce319886d107222fc93687ab118518ce40388bd0c66214461a88c11e16260445d88c310723f7445f4c35900e22f43198851107222fc1708fd11f9a22ec2fc89d6900f18cc4288839117e04f47d290df1f82230407492ad117518ce61a88bb0c66233445e4633895e20e424f824318b618cc23988bf05c210947a2880698b70b845ce8839117e0b848aa88bd20e6230261ac021095e090c11f8c34987b30348a882470496335a61ac8390486105c90888bf0c0e003c010849f100e04040778c35187a09140b18c12967b06bc59e4c5585820b4a41cc807227621b408a9267026e043446180e91072025c0908f9f0e05313631389d6980f117c21f4c01888e3ef231bc63709012f4e2c78aa0973b11cc76b44c784a6131a5bfc25b1cb12dde07f8e5e96eb0fa48f64b4b97a63e3a5a3c081213e425a59fc101000e337a538cbad171a072c5ce43798ece0de2533c78f141339c48094a059fa610c48004a01a1b630ea4fdc18b19e51f2e3e591f093e70f8c87943818fde1dbc1c049e99eee0bf24efc7c50cd5277630c8a7093830a9c92848478ca20d62422c00902c51a0e83c89a485fb00144ee89c10d0627ec17e8847108a37643c68eb11d124a4c50449dd800a211c42289db826e3cca489d2bd0ce50bf634189fb13e6244c08a82fd13d21b8e3718f8c85fb276c4ee8e5f05ea03a47d7868313f6276c4ee879b090a409450283d305fa28024edc68313f61e743c78e7112263a5400249d781fe10a24bcc6070c820a444bc468382721a0a17ec52905f91ace07f8a668d07275c48946818b961a0434186b293af122c2368f1d13d1269e4eb8d511d9e3e943f38581134e241c5a38912934f354405389a71e360ef44f549a79aa2029c7d287e713b63c6c4f489e507aa269c381926b1da1276e78d8d5113be0fc424749d79cde2774245846d13ae2cfc7f389da9693191c35e4b479fca243a59fc90507f63c744eb49ed87ea123a4d7c2c323211f16181901502111d4e2368e2a8e5f428c83247018e9e492237cc1151fe23e52374c0ef1bf91b9603284f525451b8e6fb8f968dbf06a488146db85ce11d480546d784ca0a22288c64f0a2219d2330cddd00ea152c087460f84420d64829852b0c9e09b48ca44a5894a196c11f82868bdb02046e742598c0e0a4412c450d805a48e2285c2bf051512e632685230ce912d632692850ce9125621f84838a8a04d21d0c2e91d0d0e4688791a108be1722181c04906050bf689989ec85e305bc88786571e250b6e2c3823d87e626d207acf95022a1d043858f8681e711cc345848280cf184c75d404f8b2a0eaa014c5410baa403a012c02900cd000e0dd8c6d000631cc26080f3064208f4626802518de013c01ac15b007a0442012cc6f02ee000c63984c101e60c8411e8c4d0aaa013c01a8025254a35cc0cf8c7918ea)) (q (ReplayFast.packedGroup 6 0xe62361c4d71c5d1afe8538b5e8cf304548e544e78c5e3b7a147c22f056a0a3a14dc29b1055133e6c78ce5048a35f225cc11523823afa24ac4db23290f760f48cfc828b1b0c0a243b599b2091c668431f87ba3a7c83b41458dfe051418f864d0e9e125408a86910d26116425c922d076a292c43486bf1492133c2598c070c9a139c18b866f148617e42238ec2897319e40a243b5a27612e20a2c4591eea0c7c34582ab19321ba41da82b30c9a05121dac31f14362134427864d08ce117c22c86cd0b0e04d421f80ad076a0c2c2758545142e3b9c82683d314321e541d646e9863e213442784b98dd22cd425c46bf88821d920b5c16b051519e6348827904761a2c1558ec8863f19e434584950e9e1bfc18f869108b2393c8d186be863f0c7c3dc8a1f1f9a286a3dcc7b91e7211042228aae8f732a8c7ad8aa68d7f116433c868b0d2212543a782ab0dfe337c8a48659022a117c72780e9023a39c43c78b390fca226435f85f90f723b5a35fc4950e9e1a2c08a84590d22393c07486bf02391f9608a84590d161a4472780e9023a39c43c78b390e1a1f9478447b98f7213bc82f84dd1dcd337e11d8cdf063e18d46bc8cf51f9a286c1178a4a99eb287c1178a4e99bf08ec08a8e4f01d20474738878f16723b245258f5b149d2ce650f879b14351ee672791a30511133e26786230cdd1b0636091f68e9f119c4108919092a1d3c4a086030d160aac34884590f72468c7278d2c8f73246434587b9045e414449247b9855635ea3a7c8010ffe1d3c374c64d0d221a2c11d92270dd212e23a7c9190d160aac3dc86c51cd61d3a3dcc91910021ffc34582ab09721d3e7648924892b1a2c24a89430d87119c410449588ce208466f868b05561254348869308be26bc11d8a51045e35dc3dc86c316721d3c67a47b999be1a2c24a89af14a208bc348823b05561b3455d82911add133e26784cd1dad1ba623384590ce219d427187b8892b1254362846721411b068bf8de11cd60b540718523a1fa042224ac6ff0d821b142c38cdf0d221a2c233845f08b22ac408a8135015a148c55d84491ea62aa47278495087e03a454f830b023a0f4c8de83ac8a471a2c45288a10d821a44349845f08b210fc2758545076a12cc291904d153e19bc55483d30bf21ba224ac46708be462424a4cdf8d16119c5108cdf214135b6005807699bf1a2c1608a2099af04e464c46ff8272337a0a2c45f1b36335c0948d6c81bf037c01786ff028935b63a78db117f235761008cfc8e9f13bc3a74d4b848e3112696c6351b65346e3398b3d0ead1ebe08a87af1d7d344609c812e9a03016484e4cef820633f20b0c04702c1337e22c848a99af1b146cd4bf180b213bc0b84b39840207dc5f88e451a212cd63628e6a89731a44349845f1f3a12e425a8f5d20c238ea36cc415239d0dce1b98b35167102ce03d86ed013e02cc07586d88f0319fc08a87810545332e352900e996f44640874cb382be00240e44b3789da05c400885ae86e70dcc59b4ca78ea21ecc3d484910a11328e8fe8508994312f40bf84e10a11327e2ea85410b5532760d29102992f01045954c95836208a2649c1cf173e38bc5b54c919a962ebc0ea8d02991747448a181cd1a352e968e88d3e97232e440eb81db039a32da5c8cb871722072c5d24b87839e07645c3401b84a6006a59ac3771669310e24c849b0b512cde1ba8b36958f0f941f48ac6958b0f841f48ac48eaf1d5c84d8c1104a6310a644ca8505d22aa2642d21508112ede1928b7297672edc5d94c839bea1202538ca71190632fc0e68cb29907075c0e88d0098ff4b548624c7d8c0246ea454c21d115131e604083b3230131d62ed9082945f05245174c7387be3c82637c7331f51303610c8c0c96e700dc5b94c6d858204ca363c6590d8d31ae3998ec498cb130463f497d852225f2264c1d724450bce26482f2898f06442634b7f98c62dfa2cdc3630b35318e12d923c98bf453c1a647cf88e21f3a62dd141069930f67e2834c8e671ccc1a64c3584220012607ce290946391228fc51f15491d0e2228742981b02d48b64bf588ea483a179c03705e52fce35b8beb9e4a40b25f3c5cd219a43ca3a7c74f02e9146632785190ce92f8e09b82d48cc70f7c3314be1807220ca5ebc0391c112dce264908902a9272e0228393069e272a5a5c4c31ba1039612f80e51c2d2c6e0ec81db16e50bfe23882fe8b4b16946b64b1388063be420348f596ae05f466c48c988ea0aba461c15d02b6126c81b4119a0f20462098c4c321d904660988119038123065ec8dc303ba339a45fc39f073a101c1a1810e82373b5492d4095812a03b408d45b18b622362454c09701ad209e20c8b7081a7017c06947958c8a43ca36bc5d317b202fc6ae442588e21092319c0e90bf21e522d8c601118d0d361a6801d002e04dc36b80bb069a04dc31984ab003a129c00b8133038a16c415e80b502ea2f845f181f717cd1b5e00e80170dad208616090a08daf0b0436b47cd91921804472420f82ce083c67743a79d820e9a3caced10d7f1c343f28ebe886711b47ba442999d62f740e88d30882334a46a781cf1b5d0fee2389056861f0f0c1aa830d061d0d36219889d0c660fec446834d11520f4c929878d1d621f321a6c34d104e18cc219889d07f6223422483d309021e447d98f6910fa1d8c3c782e10822) (ReplayFast.packedGroup 6 0x21be74180e918de21bc4388d0893e3191c41449b995c204dc666924717222e1404b89f113ea0fa428089b895c32b843e081371d06491c45e80e917222e1404b89b913ea31be15b8cf498af06ec62b4ae19d06491c01d851108ea1ccc5708b2b0202007c08b8f631a2e187476f48bd9f3a14ac28888bc95fb045417d49dd8f1a1e3c39d8e711d46037a3e0c6850cfe2bf2315c65108ea1ccc4ee86211a9a1f0230cc2b91555048e0918c908aa7475430c862b0d161ccc2bb847518de3aec21d8f2b06be394c2a94c91856a45ca570c57710b914860a285c88a2b148428a8ebb248115d62b7857495b714441ac8ada95bf074c6b44add8c423d8a56dc171220e001c6904ac3a1862a2e0e386288f831f0433b4a5988ce3e62514c137023a044c75c49e185f61144902495187d248da459c2c11b8522c65458137116622c45148a59245e2b0c6488ae112a22b7431f89e115b621ae1f2886a94533244570895115ba27843d58ada92a325446488ae1116622c4741929101d20acc15e8a5914522b7c73286dc945322cc4589291057a296474180e9248e00ec66c8a290e0e3c9c78a82a70c42217432584cb0362057c6cc4cd992a2324437c8ae0999b0af4328828b25323ae408b813313820b5470b91d299232a2c45988b1252527866488a5912a22a2c1de8ae10c8e045441489e0998f029c65ec09717a1324645988b115161dc609c81111dfa00ec86f40df822a377c75f8ed120263e0c06f4527827227b21d4c3a90a4e1dc24e7c2131b1d042e09c810a85e7273c179442f829a051c61843d787ae10ba0cacb5f19c606546d64c7197a236bc0ea8d28984b30946a0824f1a692e2e71790b2803731c45c581d9003531c6122824918e12ce659c8d7519a2094c6c24b8b971632f40ed8ccc832f065c2134bdb9a9635ea12bcc59190e49747698cab04ae302259ccb3919b209346ca4b93a17242da538ca71109e09141248b9296af2f6c1278bbc94c7001c5314b539a9e27ee6488d2893a307946944197832e274488889fb1a8605e467c49fb82f627ea0cbccd9198e065c0c08b4d222232b24e8c9d116ae062c5a949d1832227421dbc2e305ca0edc1a64e8b854e1fe44d543b9876e406c04783b89a4f40dc0af4ca588f24592648c1cd17a12e7e6488b9f194a07345e64ca59a4e2e7e0ed81cf173d20c62078830990331fc2138c8118ce3a2c0c18eff19493a2e8f48c809a5f34340ec8d309a3b32ec0e58cc69a2f144473b91d90ce1313e595843e966b2cd46274ceb8026001c0804cc99a6a33240ec8d7098ef431c071810c86fb0f64174837c98af000c63b4c4f826e0a9c6758747108a2e068908b1b989e2c6c62b81d71701313e62791e516f133ae0dd813718f52e4601c8be124f11fe609b82a70ff23a0c9238c1b19d60b1c645803b1722345c0964b9188b6119c08b8101185e31fa5c4cb911711345e5f08c7e99d73a0c923803b211604cc5f1810100a6435c30f867703620d1488447f9826e33ac3fc4d0b822a3082675c2c703763a2c645c1c120f2217e046812c8ff33e949368137054e04bc08987f92522217c42c8c218c7e20a634281bb057247ac7aa47f98ff2218442a868510520ae46754c1b807a446483286768e5f11cc7f9872f173910ae239842a9833076c67f4ba7974e306c68e824f1a1d2e9e5d38c21048e345a5d3c255049230625b5cc1703b62daa5b7cd0b174e076c6974b6d96da07340ea8c2896db2db40e78b6e908b070c0e0849b10892e966458ba49c971cbc76b4ceb88a6047a0e5c1cb039e33aa65cc1cb03ae2ea2657cedb198d2ed62a085d11c952e265da8b8903ba32ba5c4cb8903a62e6261bcd3f229607747af81c097272e4c0e68cb8982b2cac2344a0183b2436c8c98a00876b30dc1da8c14978707645de824517853bc6328828a9dbf0d7c8214cbf8bf239d2605c097084d092e6058cbf184a092c69a4cbf84a209146114c0b997e43746054cd58032335276dcd0d03a22ee2767cd691d9b07745dc4ccf8012333a764c0851b9d3b165ca8cc7039a32ea072c6d901c9335600580a09897076c66a4c3f989630fc1298255182930fe61f825719b13b0626d8e789d4f023c729ce5303813a7e6168d1f0396073c0e68cd91b2642645e34b63a12a2d8a74ace750be53a2e1088d0c81cb03942344e87841a31840ec81d717b9396665482cd1ad1393e15f917e9c7b11b42464e3b8b5a310c75343ab8b1e0eaa718c2b922b138be00c90c09bc30b1c64c4ddd87d23a7a6edd08b0266431c2528e289b8719340a286c89afb11c476b4d79816a401a2c8c4bf0b2135de3d885669adf3a2c7444d2d9d0603a47664823856e208a684d291056633d62298ed099874a340974015826e0b04099882108ce1b2c2d0834d002a36fa59fcf2d1bbd17ce11d925d0be619c233ed0bb167d0a5614a8108864719f4191869a976b2e446618d0903a22ed2672c7010511337e27e83e70b9933165df8cd103a2346259cc245049233b259ac2c704f5213e4278b351a7209146624b3584a6092465e484f9a8232fc1268d34905719347f047e58876152477147b980a60ecc04547958b6a442a3c5c4c100660bba3b2c5b50f15022e04580ba8e9f12f40ca8dd08c23126488a45f78c2217da37fc003170231dc0e88c568dd311c47f1453589a206b429a46cd88ea))) (q (q (ReplayFast.packedGroup 6 0x397c17a83f901f2390217fc35505fd145632c82c323b61452415c7b30acd1c060dd89f88cdf193431186270c2619340a28ebc80cf1934290882b0c46019a229c6e308a5188e311851d0cdd0bfe1e1864281fb03f417f46d584723b9202bc13908d645bc2c28eaf081e194489d922b021a044470680f90daa0cf4380805724d20a22757c0ff1f9131ae2ca8c6a9d4b189c07f8c4d0d66043c182867694cf176c6d545c98b421722322c4530132299c7c643c5878a19148404e8b88b6044c8ee43818b2a0e0487046458c8a1212734c1f51a5138160fa8cfc9bf706ec4fe46339cbe18cc76e4df7829618a26e1c61f1ddd36562fc8ee09b17150c2be4d859d624002372c5f90dc9352e09c8f7508b604b494f83f5138b19f408646d5938a12246a58022886f118409a43138a5244ca082c6d30daa041418984369aeb16346b548cb8ca2232a6a8c4ef05112d5623a8b5489d713ac70249b993722bf26a6c52f0cc237e26a5c6f50fa1350e6c5802289df10fc2779288946f1cf451b4d41a082107a69ac1451f3126262d089889a4302d445447b788861eda13ace711e5a09d2684c3df013244fa679c46d07da3f8a145c65905860a2a42fc5af2036217a635c0b5256520d60098834925b44ec7ea48c59d4a3f4a404c16719e50cee32692a1253e3dd422a843f067639ea3f0c7e1051509d675182748fc31f8482583cb08be2fc23f0c2c309da43c40b8813500ba11848a346f588c204b214ec45b02590816102827d0539148e7ba845b1a2112264e280b9004509d66ef82751da1035606a84b515490f1e05a902c81ab035425a8aa6861b11b424184888507059c14191f081ab03547bb84b515462024224892d2159035625a8523027203545558f75253e116c2368d11025a22c415980ad078e2a5c1f8886b14f9035629184b502722aa408a867f0432016c52482b5061a22c41f0809920ee31ac3ec87e30fc203a439d86f50f7e042c1518ffd00be07f406a430d88da35442448a7d07820fb427e830d152d148e25a8aa91546148c40443ab84320eaa241c2c30cb20fdc7cc89af08ce120c60344b5918a12d257ac7ef0f7e2bd267ac655050d339627f8f7299b3160478c4c838abe0bf2637ced51f19231646288b1013204dc0538b84938304dc15e89c118db0b541108dda973306ec1088b98967f2cfc3f54c6b822a156c610d16b02411b0604e855f0376084c0f0871f0e4a1cec3b48dfb1921148e224831e8a17196415f850b1cd6464436082d50a460b4a5f5cbb916d2031c5ec46638132198a59ac69708092bee7588ed895eb16348fd4af3822a467a570c1151fde48fa56dc6770c9618e2532c83300c5298680b8595016a2faa462c753118929665c8895f812e2e12485d12117a1231e7ec87d8918b0da4404895f118a2bdc09b811512162bc452c8af3117a298432388c694b30da4404895f118a2bdc08a863f118d27be15e82ce918f20a44f748c58ea60da440488c7118a4a4a485c753121527d690291bf2261242e1b48809121627ba49dd28d1041242e1b48809127629844af890b14b227d457b4a598d0a1cf452c49f592162cd41b48809127629844fa895e92770da440489ef06d2202449d884b15e528161358e7492770da4404895f022a28141b4880912be045449d4a599d123a2c3f58af51d464812502cc2115ed242e3a9890a93733dec06d4771857a4aec3b849939a9e0b2c6cd490b86d220244f7895f12162bcc4dc8af715e6264c530926d13eb2bd44eec67f024648124dcc993117e29824c9c1151a162bdc49dc659057e26041438af5045a19fc902917b0fb1242e1b4880912be27bc4258a61117e2bdc0dd8d290ae6153c2e442fb8cfe48147a782fa917f04544f8486f8d0a4b146f546e189fa0c3618682190dc121ae1f3919c901719fc641480988a6173625a893a8a3f18fc43544b5826e202440592911216322c0dd8211258234a2229c8b108a621bc25a851f154a2aa433f85cd204a1e3c7388ea31da2404c34d80e90122155423e82c3135e3e6422c846308ce22fc1ce83b30269232e339810f0dbe0a2a315ca5920b517365548aa504f22aac81282b913b9147e08a862b0d16412c2c382c31cd22a9c552879b0f1e1e4c73887bf07d2086428f85cd09fa29f47a48f4a8c572a9455585ef9d56409225ac86f08a622c4002862b0bde12d455388718f3618666fb8afc8bdf2aa408a8aab1052186491f84310bde1d02315c11511da2aac07288290c7e2a9a072c62b0e6611d4915865101c9037e4388e711e5a3a8c15c80de90e31e3c3f582b91409039668b851106b219c4347835f1d5e03941448adb002605c2437c45310de114c4588115149221c45548005056a48fc4f8874115563b54465879b154d232e444888724663f541c8899305563f5a438ca49022a001444389f1155647bc2a982a890df2a94365cb75000912d632c922b22763e7463584b51dde3adc7ea851d0b4249149138ce488a71b2c22947c181d20a52365c137058220846368eeb2116119c32c865304821b2c80d89a48a470974291445391621f0409b886f08a63d5c15e92bb026e04cc75c88cb1b7d21be57d879b0f1e39c457e89f488a721bc34282b708a63cfa437cf5714c91f0657089b90f82212e91581371d06491c89d8f308f831f0474180e910de2be41f4884b1da1) (ReplayFast.packedGroup 6 0x2f42403c807121e254c2b0896e900f1ebc4f4855f12ad1ebe2ae8d548efb363467192ab032243f45af43fb87f62c046418ae48e1b079c6d843fb87f627dc2ad89e289cb3d1c3be8e930e1a1f7c0908451235912e674482b7167d09d674482b704e9129625c8abe87f715742b08ae28563075c62542a185621a6a0a8c993193103961488d8c80af054402b884b02a2015c07283fb026e491c2f98b911836025c5df8bc7048a2e5202bc2a102a2201c07284a500ae270404b80a7057a4aec4ed849f0956234445a857f1d2912960a88057054204dc15e908b218e129495d84e51dd6276a272c1371d72119c15e92bb138211d434489db09560b849108b9d199648c202bc80700ae039468589a887f7201c02b84e501c90ac657d87d885430a8466380e48543054440380570562235c46c89db05410ac61fd898502a2201c02b80e510960ac4272c8bf14190ac604b82b1096a03bc6108f6f0fb21f8c2188eb10e16400409082b3259d0ac604b80fd08e21f3c15782b11d062e3c5e08ed3048a2eea1fdc80700ae03941fd8d0b16090fee4c2880700ae03941fd8d0b14690fee072809702a2201c4c784e5012e0fec08680e90f5e234c4ed47af8c061eba4c7c80700ae3cac4d44985826e05423e7cff31c95139625a80ef146105460728151014e201c546809d1ae9054640380e502a213922a1c9850d79139650d8aa301de025c1548bd1147231120a8c80702a211d4446888b0a86187c3e782a909c9150e072880700ae342c557415180ae201c558867b143605445518f6f184210c422187d914fe3ac435b858723f2165454c4151900e03940a8805685631a24419898e82a3025c23880fd081e0ac45588a1b111a222c5e88689014220cc2338085026a34a41598e8d155e1f3c0b18ce302a2074c4ca8daf1b16150c7718358900f03944038bcc9d2b157c5ee4a2b8b0228ac732c5611dc939063e28bd4998f0abc6634dfb9fb631f26f9c245175535d61548bd0979f038c8594bcd80ae03947bb82b11aea2f3c05380970b022f346f9855d0abe2a4a6f9cab70ac22a3a5e7c2b11aea04e48e2809702222e445e74d759e0e331a5e7c9d9179d354650a82e914252f3e2d68bce8e5f187c3978e951671352e07e8e409a1f15845ee4a3999aa42ca02bc0e500ae28e451188079f4a04f41579247172232f202bc057156604dc4038e8310963b4c5368dfb191649ea403c057160e2acc46d88dd13b629b4148822f026e37ec645810d1da6343a02bc0571a96233425a80ef1f4a201c15785f31b1a31146bd8249048a36cc1368ce29a97015c6a584b51f4a18d47d28d51055e36ca6a5c8cd00af04e473780571e492f660f28bf8947b04946f449d98b1a165454d49ad86ba4ae24d5c2191ae91d0e67e81e903c607ac372cbf91a52406c6d8428f87e20c546f9834b17b108d615c886a81cb0a3c7bb874301ca212c11a40e58e860a3c7bb8a1b156626ac52589ad154603bc0728a3d15590396551865101ca211c75b86751cea2a344ca86e514fd26b6328888d1116103c86b861f13a619cc55684f5066e37ac91a87ef0f7e3bd24d5cab30e7a286a10bc217249d1d0e1478f77000a04dc4d684b5046a0af44e092bb1dd648bc4fe89ab13f227dc4ec863f0e8526b609b847322de08d415e8111257620f477e423593fa045411a49a9960e3af451a428385260a0a3e0c3f31db646223b8c595079202d48ad474381de181c27e8742851f001417e828f13fa04dc08a8235057a212c75c8ddb21163cec0998e610f8227e2147c2fd000a04f44668753134e352c25a828f0b02110c1578daf1ede26a44d6428f800a1dc414789c29aa3182c3038b109843182c73347c1a576197c52084b51dd61f042224a41a0ae36fa403c13d117a4a2a3b8c13d0ee244ec4038eea80af04e455f867f14822af43288057021a2aac94a8ea1082a038c2218d511bae2a1a520cabf02723c243f1877b1eda3ab45554a3d9cca37aa518c60b0f5d0a3e09e828f148228f408a8a551d063be41e080e91462156c04c8c20851f04f4754828f16223a0c9238ef91d5a08bc2f98ccf00762ba405190ca851f3c3425a860b022a0a3a786c67f056a3c3439d91d69d53190475488cd096938ae09e8e2b13da233422d812d0cfa437a795c2b91d193c9616285229d530a448184d4b82723ab46a54cef827a326232dc2bb1d5105ae32d816a94d736c46778bf8946f17e4300897f01a90a8651b8a6a846b26ec15089aa81cf03dc11a80e684eb09d43f54e038c0212e2617d0f100e2380a349c335087d1a260538471185d139e3498459229203fc27341bf8d1206fc1514f218cf6481278ec09d0607157c0f0410ba02a0c0c0854f19a36a3eb43544445888a18046a0498787ce261a370c3d50dc13c4e05a8f6a872f15d41cb4c6581d2017c085429d853a3dd218ec3b706391e5625b8794970f076c5c3474f80561d3a3c5c3770f1517de32585f684c7098c8bc402d805a3192264c4bd0991166e1f9859a9ddf16742cc85a1069a12ca5a8cb510b321674926834d1ced3bae01092609dcb0da478c46d78baa1b5a3b2c4df0ec93b7e72f826b1db93b6e21e865520512d0e05f8b428c5f18bc8e14ebd8e7a29a21e3c595078d3aee1f2850089cf139c2594eaf8aee39061fc80f925710c6e32d831a878b16541e240f986c2)) (q (ReplayFast.packedGroup 6 0x4fc5af8d4f07b2012c1c681e6827f2d7c6a781e71b5e04fc6a7818d08222d7c0cd83d8880b41e45fc419b80960e247a98da309822d7c0258369080a36b40cd8537a4be14348fe8f30880b447c0d18b3e831b353c5af818d07b3033c6d5418d9b5e04fc5af8d4f00960da41c48da3098206346d685c30336497c653850c831b353c6d7818d1b62447c0d1834399fa397419ec1e31a5106361c48da309820da493b87b11c3a07ac2868cfd1b5a068c88f413f96be353c025813f03ce353c671818d06d20e341c98dab1b460c9c7758b72827f2d7c6a781e700960da46a78daf19c6130c0ec8b5f005606345a587170f6a04fc6d585c50ace14dc29f81c31a5104fe02583691a9e36bc67184c303b22d7c015818d16961c5c3da92771b6204fc5fc81e51cba34a209fcd4f203631e4055cf631a51012e025813f0ab23c3402580a717a2338c0558dab067a07446948e131df90cf60558dab07b20f7c48340ab8ab2012c2ef8ce30b0204fc1ec847d08120d0c6d180a717a202ac0e8809b1a5243bc26984231b6622c464c8419020e3112055c13f07b211f42ac804b0bbe102419e8405078208342aa890f120e02ac2c385cb18de1f0a055c5811b62165c1df915d08ae118c055857e8b2f384c7728d288ab3353c332813f0ab200f402584d71a9e3d6c0af85971b6117ee0af859783422cfa2accd4f0ab219920c5c6eb0e22062a2accce31a9e04fc02583d908fa3d7c5e8855906420d1c6d684bd1df1156609f804b1ebe2f446a787870ba636c4282c0bf06eb2fe46aa8c98827f2d7c09f8dab060b029c0658bd0827f2d7c09f804b014e312c5e8413f96be353c09f81e781922f4209fcd4f00960f6433281e716bd012e6d780a717a2012c6d58375060a04fc28281ab07b20f943728e1b1b4514160538daf17a2012c6d5837519c60774483413f814e2f4475e804b860a029c5e88daf07b211f40258f451b5a12dc09f8ce3035600f48728da300660ddc40188f70b2e0c843c58f090ea207543d4871d1a52136c7118db30d5633f44ab84e10f5e156428285fb1c01165e03b80550acb33f416ec1871b1904fe1ec847d060a012c7a28dad014e2f446d781dd027e0c8466383431e12368a09fc47d1e8a36b41e084090b66176c6d88f4f09be14e40ee813f096e017c94d90931cda1c3c38b84471b461ed43c48481007e18ec2b285070f2236cc7d985fb065e0b7424b404b814e2f445af8f2516be1cdc6d6804b0ac706746c6404b860a0f6423e8c751b621cdc6d684df1b5e12dc2b183210b2e2d7c0538bd11e621e8c3d287a90e321d2c373878b1b461374025816302be067c67e8d8d00a20504012827d188a09846bd4563860a029c5e88daf07b211f42b184088e6f165c5af8305014e2f446d783d9035a17847268e8d19fa0d046d183771d2a23da2cbc0a717a22d7c1828daf07b2165c2b18e8c8b2f0c140538bd11b5e0c842cb8ea11b451afe0f48bf88baf175c39b43059a9e0c14332c6bf1b550c163328b5f014e2f446d78d4f03b60f6423e8907017e0ddc6638bf91b46102420083052149199605386648e1b2f64878870d1a9d3d8e0f18cfc9ebf353c01c8ff5014a34a40408bd89eb7174c82e4f539cba36c2775c0c30c52384c5fc41e79a9e11f40618bf91dd636c40f381c71a513d3e0c98d8c9e8b17841a384089e7f00e48894f3986e22dca563c3df158d3cce24c81709e6316d487a4f2b83ca078c5fc8cfd034243c2792c0bd17f1165e5af859719c607745af832107b211f47928dab068236b40ca80bd17f231d46d885b521253c960658b5e9db70c8466384c10f16076c3a880cd1c3e02fc3d98dab00fa2fe476d8d289e1b135c38e4f098f161d443d984c107b211f470f879500f636c463a8bf88dcb1b940ea871d1a52126c7228efd81822fe2372c78b0ea21ecc2608e1f24ea01f403d86e49df313240c787170f1202fc87b8bf91b623bae2e990829dcb2cc40fb8cfd034a2fc270fc0331c3e0bba76dc3470f7236b43ca8db09d7b392c5af4c4b87b211f405e8bf918ea384c64c8db11a5204a46254ea983223632750cce316be0ddc0ee8b73032a05f467e80bd1c9a2fe2455c32505dd062e6718155031636323c3cbd11a9e0f6423e80cd081236aa3a4c1a121f51cde27181af0e6d19965e885978192353a2b1c5b316be0f6423e80cb1b5617842ed8db10ac60e8c20045638a7236b426f84b716be0f642b18da31c4a338c0ca81dd02621c3c38b87870f12165c44285068ac714e426f84b7004e0ddc194923b11561d243a88e010f0e1ecc3d485970ac61424282863f033a17ec3324e95830a3632746c47d0812392e0658daa9b17135482c495b83e236c21d2c3a512b535d63868d289aab04a4665c1ef1b35331e1ba83771b56320e1a18da2989707ec6cd4c219b621ee45fc4bcd83ea2fe213fc27f02d12f06525816713292e765468aa305d229fa184c62506112e3e0948c98967f07ac67e43d999ae0f62582c945056e249257dccfd15cb08046d84ac9816a24e2535c2b5124928d692f8dac87b3326409b893c879b0f3456483d915ad28c60f38d28941b06ec00246bf819a031c06786be93c707f469449a982522fe24c8c1fd17f1263e4ac82e91299261687e8cfc91d7078c0f281e714d5234e15c8944917f23ac4c848b5834e33f235fcbf90d7e) (ReplayFast.packedGroup 6 0x14d41a18d2905e60e965af84c9068a0e6a179c04b06d2009c17986eb013d0d0e2a68d26813f01f40ea809e85e70c8470e878b0196368c1a08daa80f7012c019808b01e233f41778bd109c617646d7836903ba00c494d87150dda06a404f8d2900f6381c5fc83b30dd236ac1cd80cb21aa2d7a177ce5d1a522f3472e8d29031b326409481f31b3503c604584e30066176459881a7221e05c402e853318861964277408b9b62022c0788cfd04022fe470992b68317137c5af8369071a0e4c6d58da324be16ec25d8ca30a1903c6019808b01e23c345af819f224a2f440658dab0bbe0892078c08b1b62012c67180f1031a36b40c58cfd05de2fe47098d2903a22f441c68393006e36ac6d187510b760c943d48ca085df062c57d4037897a0da41c683931b56368c01b88aa831736c40c68dad09be338c25e80f1011600cc025836905e634a40e88bd1071a0e4c6d58da30b7600dc19282ef0ea21ea40fe850917f2062c0ca42f38f2e022a0f5c0bd16bd06360458033031a4adc019808b031a33f46d88e13068506366d88e4d17f205ce3cb89e281e3338c045804b06d203c46d684bd02e634a40f58cfd02fe06345e881a920da439a0c6c369071a0e4c0c68daa83d7022c0e48b5f006606947a784268393012c1b4874f0e2a1bb43a881a90a1a07220b9c0f102e6022a0e4cda307262f420b9cce31b5a12f40258369038e07245e880790062027c37587111e9e3742078c0f11a524adc019813f1b6103c6019808b1b62384c5fc80f1193a3572078c08b19c600cc7098bf91b622d7c078817d0f2e33f2078c427040222d2045cdb10066012c6d7808b01e207ac69481d503a62f446718043227a465c0d58d730e3a36b470d849902e6441c2b241739b5e36c46d685b50d5636cc95b805500ee05cc7ce89d71f46266a0f5c1eb0e3a388c24d8cfd1c8a0d0a0f5cdaf19c607745eb8bd081e3022c6d88daf0066012c1b48b5f03d603c469481d517a244f46d684b705e6158c06e42f39c36067c95a40f18066388c07841eb9b5e022c67181d31a52077448540dd96be14dc6d1408b9b6236bc019808b1b5a03740f58b5f05e633f40d582dd084d0bce0d58b311c4634a40fe8bf117f107ae06e8db100960da43ca87b11c3a14346d181eb19fa080420292b683d700cc0cf8e1a81bb36c402583690f2a1ecc37687b10e2200cc671874f16be037469481fd17f206a45e8818b256906a60188e3e83170694029909723f2459a06ec04b06d21e543d8871119c61d3c5af85b50a72037467e817f253608042b58bd081bb338c3a78b5f0066012c1b481a5095a3cdc5e88f4f21d1022e019808b09a2037438e8b5e81bb00cc6d8818b035a388c67e8e95084d022e6d880330316012c0198db101ba2d7c64e8cfd068606c4029808b23f2442403b90390bc23a0c11440dd81ba338a0c7cbf9171e366a06ecdb1006603740c5cd29256e04fe726899081bb0374078ccfd0402101206ec033034e3aa421340339a9e00cc07880dd027e063c26b803d2036062a0c7cf2b1a5100ce06e8ac319c6353c1d28dad031e00cc6d580dd00960da40d440f181ba04fc6a78db101e22b0c01e84d70bf503c60198db101e214ec2f48dab1a9e16fc48740f1806636ac06e8d4f00960da467180f11b5a063c0d4c0cd17a20e4c0c6cbb71b4503c66a780f117f207ac1ee40f19a9e36c459f80f1027d00ce06e813f1a9e012c1c68033007a135c17989fb02be068467e81a903190d0e1008bf885e70374019813f00960e345e883871b460e2c6a78369035236c42e984c91b5a12ec1798d2900fa387c190874919fa07a45fc83b31eea101a179c13f006606a46d880dd09ae00f46a787b90317057c5fc81a107b900ce06e804b071a0e1c6d18d4f2186062c0d48db101ba012c1c690c317a20e1c6d18033027e353c1b480bf013e2fe403e87b91a5106a606e804b071a2f442828d4e81e306a464740dd9a9e15646d584911a9e037409f83430a7a15642f58d4f1b5e36b42e180dd027e36c4179841101e22cfa2b5cbe117f103c66d88dab0096068460780f085e736bc6d885590a7a17ac6a78dad0b8604fc06e804b05e62cfc0298db1007a0da40d08077064215aa2accd4f01ba04fc2cb8db10e92156467e45979b5e012c09f80dd0a7a165c5e885af1a9e2cfc01e8055034201da2d7c13f1a9e3b6c641459786d2165c6a783438e920d0a2cbcdad1a9e36c459f803d1b5e353c02a81a100ee0c842b58bd7082115ae3b281991b1914f606e853ba23204fa264c3470bad12460668bd081bb338c6a783a501ba17ac6d78dab0b8a076448743a59a9e07ac3a142f39b6236ac02580f197f248241d240dd9b5e353c67181d900960da406e8bd1006203c467e81eb1b5a170c0c784c921d21c5429c853f0dda36c40bccd29013e01e42d740f18062353c0ec84c3027e012c1b4817916961c5c3da81e301e107ae36f813e81e302fc93b8c211a5103766d78d4f19c60764261813f00960da45978b330712368c01b81eb1b5a170c0c78b4b05e61c4c38b84170dfa1ed43c484910ad6159c28386950a7614f432f8601235a36cc3ec87e30c6a1d143bd82431e8e037407841eb99c600dc6d78d4f03b2130c0f58cfd02f22d2c38b87b524ee36c42acc33d0f721afa0f5c05503523cfa0cdc1eb031b36c480d86be827f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0008daf1b6214e42da80dd005500460168001166e00046718daf004e36c429c80f1014636b42da80390021037601c8054814700b46d780dd084e01560ee8bd080232f4404c90e8800336bc598802d002216cc02a80011a9e170c6d681a30329000602a80110b6634a46d78b31005a067c05180011b61028e0cf85b3166216d40ca8dac80ab00442d98d291b5e00b467181d300aa353c2e285c30b7200146d58dad1b620b440518bf91c6e0afc95f4055802216cc6d7802d00aa069c0d28dad16be16d42e08db11b56055c5e880bd17f20ecc51740559a5236bc67181d300aa109a078cce302a200b202ac0550efa36c202acd291b5e004401685b5027e36b2008c02d01e2004402a819f05ae0b4405189a880ab00b46d78d290a7e03c40088ce303a600ac6a782d705a204a45ec402b82ee009c0d28b5f00560da47654011802234a4016870d1a9d00062768171032a36b40008054832702f45e8400183aa2f440008a62802300b46d78d290022064a02ac427166236340ca8dad033a2d7c8828055220d0656268819b2235004629f8e1b13aa06540088da31b5a2d7c5e8923b098207541bb874c832734a46718daf03a600b40a8842682df07ec4c941519b1a06440c9816e81e300b40a880f1033e104400241519a5200b40a88d4f03ce43c45ec41e782a235d46a7416f9b5a440c5af415181e200b40f384ed21fa43c40b8816f17f201746c68b5f166207cc4cb815103d507ce5af85db018a36aa0f3c1e71a5107ae0ce8dac83cf36c464c81fb03fa26a46cd40f181e236ba0d4c2b91565066e274910100ba14ca02ac03d00aa46dc03b4195833e1c7424c910682a3134429940119f2244740088f3281bb069c88080ab800e1312016ccfd005a353c0cd802d0156353a016c02d19fa027c694820d01ba406c6d881ff02a103765fc82010ae636c201cc4b71cba029c7048db106d2011401c80dc813f027c67e41578002029a04fc20d03e60542016c02d1a9e33f40cd8156805b00b45e880270063025c002402d805a36bc018809f035600e470480f199c634a40e98004813f33f40da80431066027a051c9d11a9d00b66d7802d1a9e028c5e881db0009028e0168cfd01e2028a0abc33d1a9d028e6d78d4f19c60764002402d9b5e00c40d68ce3005a2f440ee8004805b00b42d98226813f027c5fc402d812233f401881b116be014410680a317f200b455680a705de4b2491a83d323f22a6a016c08103622d7c0d68daf02ee17840028833206641e4022802c814733f404fc2ef15c902160428f90805b027c0518157064e00b48718024806300c467e81951b5a353c0c181a9084e353c6d7841103b62f44713911c832b00c40ca8cfc839339740f340f18086353c0f480f0835336bc6a78ce303b2109a0cac1951b5e353c21381db03b22f4488f8ce2832b353c0c08d8c831b00f48c5417f8cda1dd4906403180622f440bf8c0b004d05fe9558cfd1d2a2d7c0bf82dd1b5905fe268871c82f31164716416988b2413a03dc4010bc500c6112803119fa39746d88daf010a029c7c880a106d2338c022803909862d7c0be80dd1b5a17846d580c5080900c60188043106601ec67e4031a56e17642ed8daf19fa34a46718dad1b56074c0bf8001006207d46d190a917f1055e60e8c1103a631020aac3e71589054e1ae90ea826339ec52d40a381463682095c12b1b3e0cac5ac412b864a0c9c5ae409f813e369a072c16f02da1264003815e8147336c0e98d22813f34940e98cdc8117003c00e87330145012e10a8996806f1b1c119403382720a72018c3251e7100ae2618e190261009e019808b004e00ac7868b5f0baa039467e87471a5208340f98151044d00ae04580330efa338c013808b0066012c1b4802b16be00dc694815317a200c40e881a90dd61c446e88155097a368c6d681b1068a1f1a01bc747004d00ae02f802b19fa00dc69481f5031a2fe201bc0271c26071c04f402b99c600ac02f808b004e00cc02584ed193e0d7409590eb02e2069c6d68d8d0f2e34a40e481d117a200dc3a8871502ae131c12882451b6631141328d7a8257009c045804b071a3ba404fcbd103d62fe203dce6917f1009e0b4804b0066022c6d7807b1b5a00040138b5f0356027c70d839a813f06ac2ed8224804f012c019808b1b5e01ec6d6800117a2392c0bc8cfd0116009c5fc81f50ae634a2013c0330116176c0258daf00f636b40008bd1004e0da459892bf203634a404f86eb1c3a14340f98da31b360dfc1c2812b0d8a11a20bcc04b0066022c6d7807b1b5a00045e88169033e43c4792416980f636b4045803319c605a40ca817f130905a60258033011636bc03d8dad00022f4401881dd06d24a6c38a86ed035205e2000ce5d1a5200045af8153a1fa33f40fa856a80030004671804301ca33f472e8d2903ea03c64198bf881cb067c8788bf9018a299c11240019cba34a429f836903a603c45af90fd19fa05fc87e8cfd09c2397469481d30a7e12dc0fa8bf900a6425c1d98dab0b82159c3d687b10e321c443d38b4b02a6141c00080e502d103c625b83690e9e1c5438b87510f6a14342b38da30b820e246d5407b811600cc02585d909c603c467e82ef00f60bcc29a8e9507490bce03d80330efa022a03dc04b0066022c0788cfd05de2f4427185d91b5e01ec67184d1035a) (ReplayFast.packedGroup 6 0x7ac7d2843312b22ba42918e83056603a457089ea83932b4c36089a683271de42278378825f04bc23e8057025e07ac09d8433014e3c6c0f5813b039210cc097848b08b63ae40538b85012e3e044f282bb0325072601381e503910a2604b829c83e71d043858afc83cb07ac09d8321025e10cc053895f134d04be0f5802703e604ec52a828916260794097848b08b63ae422a8ead096a0f047d292470a4600cc7418053058e0ec41d99109087e193c32589ab128e0a6674d866d092a18e2144c12f1c5607aa0f9c12f03d604ec7568a5507e206720f2c12f03d604ec245845b1d723ab425a8fa50866255c494891d0c16196a097c1eb004e04ec75684b51f4a10cc0538289053207cc0978581100e0d5c4a581e5120904be21981eb02760a2414c86850916116c4f6812f05660b1c05382d105420e0448442d1920a0a8604d829d84222de214cc289004e07ac7d286850276122c22d8eb9086624a40e48957100e0a82144c43303d63e9409d87e704550a1e823837c845716044038ca883fb110c1d041eb9eee07aa0f6d29f07820fd40f6895c83f725dc4b8855b08664a7c7ba83f108d625344b1810b05d216046dc41eb83d6009c94f852300663dd41d88455087e07e632882c483d7009c0f58433253e100c155819ba53e00c40cd8fc883e70a643f4867683db0d540138433253e00cc7ba83fd015a11ac4a681c90c86258c491876d131e110c305901c83d7009c94f83fd03920aaa0f3cb431681079604d8d0e83c7009c0e4c0331f9200c4029826b20a644220cdc26b068e19da013c19b119a009a0d1c13d086600cc8538110833b04f44e28032804f07240d18099033604f425a8433014e078c3e28027201a269a013c19b086604f40f187c50392029c0ce80270cfe068c25a86950ac204540f289ed19b1079604c840b1f2e2df438182e90efe2b320f1c4330392066c0d1813d033a1a5419087e7134e160473241a38336009c21980a70346279a0e4c027033610cc0538911034725540d140af981202bc655419d804e066c0ce84331f4a2b9c04c80a713d2068e2918033058e41e45cc419d9f4a25ca013c4330336029c01384b5033a180409e8fa5039202640d189a70642277a0e4c0a7027a38c44af89ea804f10cc0cd84b5033a07240538601027a3e940d181e3004e269a0e4c95924d611120cec19b039204f4219819c8393066c7d2843312ae029c4f4809b027a3e940e487e712c239020f1c43312ee029c48a8601034710cc04d81a2839316044038bdc833b029c4af89e8833710cc0cd8f770faa2a445538abb12824a7c01980ad033a19e455a419d87fa0fd45418a9d05d20bfc3e48a4c8337066c7bb819d0faa2aaa0cecabf0c0225142198a95013212944a2419b9eee1f54219819b033a02642198033027200c48538b84833b0674549419b9286066c2e641a38ac22f7c5ee91991cad0676458819b9f6e11120cac6510511064e10c8c9a831f18fc530418b935e20bc517828a83032a547448a4482e71a14151416f89ea1f720abc5551c41054e04b89b8827f3edc956412b8cbe28da081c11505f503964ec8bd2819f097414340bd891204b204fc3d511dd00de17c87c0806304e408840279bf6399a000c02916be000404f8bf9006e009c6d5923501960d445e883932151009e0008029004e062c0188bd0806f2d7c01b809f17f202f46d580cb17a20204819810e817b2d7c04f8bf91c9a33f40008e131a5207dc6d883b3031d027e05e8000806f353c5af8001033603240678bd11b56326487c8129199636c2014cb5f0002027c0ca80290baa177c11085dd1b6236ac6d68037084e040c70980e51a52338c0e8815717a1040e0628bf8806f065400080290bba36b42b18b5e805306541128195041a027c5af8001006e384c69480291b6205bc64c4029800215047748103027e04ac6d589810cb2032c014857d0d922f440a28081206645c205ec0c5017a36ac0c58bd0806f2fe404f8001006e05cc6d8403797f2027c5af80010a8213b409f85ab006e34a40c9818102a607e49418174832700040c58192832b06546d8819d033506560ca8d4f16be00042e983d883372d7c5fc80c31a9d06566a7809f000206540d1819b1b61068e09582d0832b353c5fc895b1a9e2fe404f80010a8213b40f681e50b5206546cd419d9a9e00040cdce131461065669482bf0465063e2718c9e83170e3405341578316029a04fc157031e0004709809f1a51063e0ab8cfd1a9e00040f18e131a5106066d5830516bd055e67e8bf900021d1c73441519b2e36a40fd8d2481cb067c71484f10946135c0af800921e20164072857d0b06177c78b80ba81cb067c07289c1044904ae2a084ed0b520afc08140dd8256037209fc5411ca903c686c8acf15c60f0c57640dd9b4a2d6c1948d9c818f2b041e640a3818e028c06e40c7818e2d9a06ecbed0182351a063cbaf018e2f2a05fc4cb0a5632ca051c0cd017e2fda01cc52b0a5201da016c18103063622015d0c90ae2029a008c22b16f5000601680010022388c6a7802b03422d7c0e48011005a36c40008e231a9e00e41ba402b805a000459b802d002200046d8802b181e2fe201ccdb10057388c0f88d4e802300042b980111a9e36c40f781f1031d00466718011000200ac72e8bd1005a06945af901b1e4900ae01681a71b5a)) (q (ReplayFast.packedGroup 6 0x254013810302562acc33f8095004e040c0958b0313fa25ac14e8b07240a048c3ec87df0e760a2446d8b0311ba04dc9178fc102122b4457b805f130d0a760958095004e040c581829d004e29b44b589dd13f90a266488a6c8257040c013812b155a009c081812b13ee259446788d1068d097e5519159155d04ae09582ac840b4aec6df412b82063a0c07480271bd61fac7388ea3240e3b444864103812a04ac0818abf0256040c2f78ab683c727cc4a5412b82060bf404a812b12ee2dd4587412b83c6040c17e812b12de342c585412b826e0bf40dd82b90256322c15e8d2a83c704dc08182fd012a491c10281e314b225da102d247026e040c17e896f11ca238c94882c717220a220f1c13703c6040c09582fc83d7422c09982410d0504ae6f5858d0376084c15c886f0fd61fbc6c789311e5a1cac10241219916000a081c12b0242040c16481eb156a1e6c3c68eb104bd0b260578102853b08c40f1425f9c862ad2118c2c91cea097c94c412b820604ac09081eb9cea17e412f8e671d864a643ec8431056636120f1ca05021904ae081812b015f0af409b92bb02663f0483c84b5134a097412f8109015e014c170803f1df504ae0908fcb12820c9c7c98aa682430484081809512e204ac86881e315f104ae04a8121022a280c0f58b0c8243040c09090d10256434425a81e3997e3a5a095c1030ca202547088aaa824319fc04a812b0559040e08181e3063e08c41b68e89056e1fac3f88e711e5a143c7518ed51fee155409b92471d063a9407484b5088243cc20e83c105ce0dc4090895317220e6a090c555022a05cc090809103aa0e6c4f242319d4a12d42208231053a096c4804231888219fc32382b704610c7e04a831f12e2280c47388e9068f3a0c94880e906670acc570431f812a04dc7e084b508820b7412d891485bb04dc7e0829d9a5a12d20f1c095020606740f1836d1d121fc47528ed51bb22a920f1c19d0cfe078c58289250dba191c3f587f121a63a8c76a893520ee24dc76f85cd07d243ca0f1c67f08ee04540f1886710c63a94524840b088219e481283e91d861e34405913f0bf23ac43a28557012619c431e86b70b1616243ae878483c7090c03ece890fd63a8c7fb82b7022a3cb40b9853f0fe23b547388d6f097219fc23b908d0a02047c08e8dd9085a0f4403e802f24e61d6437d875a833b251408a8ab91d4a2aac33c902507d2110454a878f0f22202c89f8ec31ce23ecc2aa80910bf2047433b80e9083213d4087805f21aa0ccc1cd8347150d040e08181e306da19fc14e8449063e096c22489b7033a231214ec9bf16ea24ba0f1ca4f089219fc4628fd10bf20b72081c0950206078c14e8e890fd639c43d589ff15fa25b214eca0312e221c458641e392a2078a118c3e91f4d078e33f812b8256112418f825b053a27aa095c97503c6281a081c09502062ad43d58ab8820702540818e890fe23b541f4848121e6112455383271281040e55e894508920c7c54a8115089219fc4628fd108a611c40954095855a499c081407f8882102c15a81150cfe11dc7e98ec30f1a1e3c3c882310c121cec0fd8e711d46124c32482a300fe025434d81051aed0d166148d530832359a1a1c44121fd0cfe08a8441067a11dc2058e6321e644fc3c6878f012207ec7388ed1101603a42aa836f021e0d1c86a833f073610fc45f8b26867b19cc2fc8ec2865319142e64327804e2abc07f8679204a2a443c78fbf1dc10c1687990cd225d08c615a81150cfe1e343c7873b1d46377c0df8ebf0d3608c42c842fb87a2163c5f342f38c4e1f72177c6591e96482c277817108be13b482542df85be10340fd42dd924a292463980ff1dc22912168cf971dc22a3215fc09b0c6d0a860dd85610136078438f87250e761da491f844f06f50a661f283df14f1040e08182fd05321fd43fb9292853b39fc0cec5f90c02067214cc299108621049494299802a009c0f68fcd0256116c41041ed907620f4949412381d203fc95684b48207040c091881910364a4a091c0150206048c5ba88e311ca4a4a091c103004e235c46c92928207048c0818815102e4a4a081c0150206048c09b8b7511be2384160893a8207009c091810315fd048e00a812283cb03a407f88b70969048e33f812303ca07b212dcddd240d079673f81e50bf218042b0855d096a18344a941ed8cfe048c01389650aba3a0c07480ff1b7a12d2091c0150245067630684b4824721c40ce813702463f0425a41238cfe07b409191ac83db009c4398875252507ae3c1879a833b142c15f92bb226e08dc12d825f1c9e19fc16691f71cb61b1c276845909ce04ac25a8ce90aaa1a7430b819c83cb37d43cd41e3a04a1e3c7388ea313c1072605a8a16833b1804838419b81f601c40874027827239bc01383bd055904be2278642804f07b40f2812f03d604ec013848b08b63ae475684b514aa0f047d2819b033a27b40e492470a4600cc74181a30be600ec0299109058e0ec4627864f0c960a6452b8ad3144e026410c822f175507260f5819d0276009c4f6819b03da0794097848b08b63ae475684b514aa0f04741826b1d36072452b419d833607ac09d8ead14aa2c4c0ce819b03c507ee33f8a0e83db079409781eb027629547d2897703da066c0fd8b12833707ac0138e83006604ec7568a5507e2066c33e41e5825e) (ReplayFast.packedGroup 6 0xaf409980ad1e76422c95d884b1d720b4c34a8205218e0164143810d22de022416c885b0fe6215c1648860850f12d46ec878f1ce23a0c0748a28840b04dc16982bd026602b475c908b25763c2c1438307096a08346ec82050f32122437b84a7095616a41db83c11c1e036204ac13701290c1e09b830381f60432169c2bd04ba0b4a0dbc22117c505d657e89b2800f414c2958221232a136c0b18c1b000e05d40db42d1a1622842164c79b0f261efc3cc86f70f1a3ac41f482191152198c77a858d043213ec27b8681203d0afe1f184fd0cd10abe4bd91290d750ab655b8deb157d08de11b8cf4855730e46c642a98bf203a41168270854f26743d589a081cb16cc07240f985ca03e20a9c73302a5049e0ed8126853b00e46cc40f180723d62063c0c701e10a5e01c8056851312dc7984287807227ba13bc039119109d601c823e84e700e478f4271807209ca137c03904ed097e01c827084bb00e4157425780720aa2104c0390555081e1c98d8a83e71a342fb41b38072325a0bec0391ae505a601c826e81670f241d4402f805e02ca0b2c24304ad006e106801a81fb090c68d40f981fa03e20a9c0fd1d5d04c620a8834824f324c5c341218c9e3e2a081c2bb18d5033e4c18216813b14bc0984095a4a200e601c82a7004e025404e893c815f11d404787470205027604a8039054e009c0028f0b013a02bc5468afd0e121d9c39186f30e061cec04b81150376084406781e1156623b40908a4b1922113409381531e262a620a9c5a1131204a47fc4127951a29fc5ce8f02815f00e41538005012a009c57e87030e76027408a888b037602bc067c2b902e502be2a98ab2813b00e41538095004e0014556821d013a2a340dd80ce813b00e41538005012a009c57e87090e461bcc556809d08ea001410e8097037607842aa80af15320f5469040af86ba0fac6f68f671fc5027604a8039054e009c0578aad1e162a8c002824314fe02745468097043a48d457e81530e121bcc39188a914fe01940028aad043a089c0dd80b503c2077c54c8555029e479c61b829d0e261ce414b82b5024d027604e8af30abe0a1a081c1c303824484046839f093600244188306819f2bcc78e87230e1102be0138039054e0254556800510de2aca04ac0cf0072025478585cd08820a9c3ff8801000a0844057868b0aa624dc1ef82bf015a02d449c8f7d0b4210f432b8653077e457422b8f18815f00e41538005012a0844067894511a625ec4a087070c0a02bc3288223126e029c162809b1761033e01c82a7012a24fc0b28f0b0b9a11041f484810f1e1c843c68727000a08741138a0d0206033c535817d1272049c49b809b0605049e345847502d2049c5948f3482fb02d41044169964a3a9c68240cf80720a9c04a913512821a2c78585cd08820fa424087930f7e001410e82c30516412c32c8587019e3eec177893482cb00e404a8f0b0b9a1104153893f07d212043c68eb11bd62512081ca0d191631ea068c5291e4d02be01c87330aee11d478586211e4e2b747b285290a3a0034864830702d1025608a80391e160a9c029c00508a618646ec40398072009c04a805316121a144b481f305f9014e0298039012a2afc02980390206025417e8977012e2bf438187091ce21c9c37987230f1e1e7456a80af16221124240917507820f4c5748aef06ba47e46f683150772161c05681bb0422081c06881df03c205940a7817d0006268c166852d036502be04a803900a625dc17e8afd1ce21e3c3ce8ad5020614a4742867680a702bc12e803905fa014c08a92cb13e218fc53a425d815e00e412e8f571575097601c8103026e0af475c82fd1f820444645825d1e7604cc08984651722081416481bb057220a45d0863f12a9065e08a90b10dc6110454986b3155102be08181970559014e7ab89728073014c04a8027015e2acc4b589fd00722c1c04b81371f82380c57b403980a6025401380af12d627f401c810280a7009c0578275127a09d40578053004e2abc31f811505723d5412f8f2f0fd603fc2fc8e7105a109d602980af004e04dc13a89f90247048c0864275815e014c09b8fc1096a19ec013827512ce18fc46391ac84eb02bc0298d0b026e322c08a80270e020ae44f8809715c229a407482bd021239847bc8ba084d74ac46a1405380a60ab2118c45d0b3d014e0818053046202bc013826b121a09d44dd426b815e040c11880270666203440781371d064a4413582c705110cce33d81f383e629ba01cc1371d0600e4074833302650a2648681bb1256414c33b828911f108c611888bc868f04dc7e04197826e491c0298039032e2e4409982c7064d01fe08a8d09088238cc76180eb0bfe01fa134c6e3152102be13380af0009079629484411bb20cf43c6863d1fb102be09b8267020602547e084b5015e065c7e88a06815f3f0425a8441032e02bc0f287db137d079633f81e50219065e42583470072014c2958133058e065a133c2ad026e0dba029c26904ce32dc33b4039a48e3a0c1a3805301f600e21b7cc8b10590d5e6308e871d9a39621a3c67704d60432193c31f0e8e3a1c7678c60863f32bc65c8ec485930fbc2cf8e29239a375c532425d850a09740864205869a081214ecc690e8e2e02144d11b1916083a095cba903ba32ea081c027020604ac4b482fd160202544378b088257))) (q (q (ReplayFast.packedGroup 6 0x3b0c3c6878f004617e430485ff0e761dac0fd82df1ce23a8c03c827115fa047c34d8323045a159c15287ad0f66050c368849706b600bc188859307a60eb202ec00700ba037c43d405d800e017400381f5000e014c0b281f300ee02c4290864d1172188c2ce85a11dde19bc09886d4816302c4223879d0f1a1e3c7588e711da203a477b8113022a1b8c0c08ee10bf23b0c528873d157d02c652180b1142501de0f9800701fa01dc0faca8301bf0f942d3407780a619444e980771cfa037a03bc11502ca1b8c1f2879d252e01da06fc279082e001c54380df150907ce0b28053022a001c1a181f304be3f4c3c687270482072650f8a0b246614844c585870b420ad40e492b283e70454229800702ca04543988a1f03e61b8c50a41f3800e05943988a1307ca19441a18fd30f223ecc029836903e60d6433a8e75131613d42fc806518023a6436d8a1683e7059408a81f300ed05960b280071e1603fc0b6805d15062aec223867f18e623146ca8a9082db03fc3138c4d0d6638941374165800e0d0c0b28fd2824339843338132823b22e47ea40fda276227206cd069217a2e7a058c73d150d014e029807d800e01760b2879a80a7001c02986cb1569014e08a800700a61934090805d00fa03a40ba811d231239c43c78485204a01a61e98a9a80bb0484034805d0c9a04540038dc31bf20e441208229143a282c4c58219101101f60908115000e1b8c03e84531cbe1b2c547407d800e01a43268121041211043988a1d14420fa476185f91c8e262c10f82291646309c3498d4680ef001c10484850f223ecc3c78ea3021e017c03b8e0d061601f42fc8ebf150a2a4c223832f05ce109203ecee101fa285203bc4850f1e39c408a8007023a1e447d9834308a603bc5108a131d860cf420c8b8280d3193408a8e6303e601a402e91350c9a045473184531bb21e3c738920b1e96001c0b68afd00ee2adc447836d112601fa03bc007045200e41f4833f14a2266410f8fb880d31934731811503e6001c90c864d1cc60d0c240878f1d4644d402e810f00be01a42fc8ebf14a2001c90c834309021e3c7518ebf156e2dd454288a3113e1e6437b850f1ce21e3439d811502ea114c08f80eb01da102c20d82eb1912024c23b82b5043206fc06c80b501621b4c3d8875b0ad21d6481f868709f101a6087826f0ce606bc03b405d917219341618e6b24560a2c03481450db21b3c8a3805d00fa334c0fa9067234507d67a58c2f021d01f61618e6b00d21b648a3864d028a1b3c00381152432151424285790f1e385c7388f49119501a6145864d022a398c03481f305dd01a60038115243212143c787991ce23a8c37b8f49021e017c1618237245622e442888cb0bf2189475f8ab70432036405680b50796168c54f4053822a001c029806900fa0a741538ef7245203a40fa811c854f04540ba8453088203bc089429da43212143c78e7104be3d0c77b425f822a0d0c08982418e62114a089ca232162282a03ec069022a1944090807d01d205d4207861f21ae0cdc339407d80d23bdc08a800702ea114c0778dd9143a3aac5114069800e11f41048001166201a464c81071b1a17cc5ed8a1d1446288403e8a0a80d319447ce8775000e4864242878d0f1e3ac4751811280a7014c03441f58e0639c4758878f1f1a06020f9c0e902e907ae0a6814704bd014e0038f0b022a014a0cecdd902cb1e3c7388afd000901a60b2811500d23a9422984411bb242c43c68e9106d905960b2812082eb047474e845282cb066c01c847d1cea3e748ef8001166205fa090c0072432169a03bc10f04de09c401e807700260904209864b0fa1044e73a85f91d7e0ab2034c007033a2afa02cc8bb10d1005601082e121ae0402003c137000e0b0409988210226116c933926d002a0b741408731096a290408691ab01d23a2c738878f0f360dbc46f4007826e32340fa8059022a001c3cd878f1ce23d5c0ba8291023e025c4e1400780b201a40fa829d000e04dc0908a3f14ee08bc6438e1502c9048602c806903ea0a740038115026e048439e86e314ba15dc6458c57137d04861688859142211042238501096a28941ef81531459001e09b8b1f248e17cc0f981211836322c5c8800703d645dc64c82c719010a7609b820584ba32620fac039026e3262034c137053a3784102924700de01a402f813700b23a0c1538ed3165642740fa836d191a321c13e8c66854f04dc01c82d6853b081409b8dd7248e01bc74180e9026e42840898133211604741b78e710f1e12143ce8acb115e22b42444205844a01641028137248e441402f81f506da3e841534205826e0164183924700be3a0c0748205044a07d41b68fa1131a1be44d041f5826e40941f482190f3207d47794205826e0c1c9238e83007603a47e08205059212d42208dd91d1e1e642fc86f7053a0dd41b689bd133e1f6c4d04375828e491c02f8e83007604dc1f4821901b202b462f812d04d6118403587d10c9e07d429a867683eb02b462e8be503ea217c634436f9ce64092199c5b51ab50c1e88686f523410b660a684a1028e12c4318825e840b104c325820524190b2678a870710ba18843258f0d05390a1e3278fe8840b1854325891280b304dc75c84671cb601641218095826e022615e908b218e04446ed81a505a9016609b82bd00b202546364059826e) (ReplayFast.packedGroup 6 0x40d4246912707da15fc62b426984823ddc446408b811649b4400408ba4da0d3400782e30116220413481211066382a045c88901160d34137826908de46c2137c895002a227417084a7093e14c46db887c81170d3417082e50e661e84440808b202221f2132c3570009097e16686fe83db007483785df03d908ae2c181ec82130014007849f031e2e2401c8162802b042413282052276003c0888e8305920052102c265040905160a285c8821308ac1328109069a12ac24f8801114a097c01391c513da220444a857b120509a6017888c84570994737888d0d2a44ec0078021003a005c45c802f22c208ac40f4265827204dc12fc88d048300bc400422b907221b20f6c4ab003a0714067418f973e0012090c34d05c20b9452f4109801e007405040cf996a0012011c44922a5001601180cf005e001408481ec819f001409b8023005e033a084c02704be3262078ced11bbe0aa475f4023821224040c789150576191c090890d004603c4482418f831e244411588b3000908ae01c800504ca3152084c12104562432011c241186a063c4888109062a09a43fb87f5087e105401192008483063c4888121121a001c48082410f1a3ac49338dee84d3063c488864d122a19444808121121a09a475d890484d3063c488864d122a194448082bb0c9e192c31e81090fee1fd4120878d1d621b7435e8e5105fa161c4878fad0a520fcc2f14241831e2444090890d02123e346ec8485120e09041f482f50626243a0c7c265031e2454134890119163c3c63d82c1141909a60c7862b1229063e090890d031e2404115c0070009063e090890d08923a243f88ed502423f4c486412184be042481d89e90d2a27b41154109921204840848910824302d400292671096245448086850b2a191c7448bf30fde241439592a70206109a084c909000a04dc0c7890d08920f4c00389010c820ad4134891524da0b0417e812112fa120447f878f1f82143c12091c9021109a61e983a6831f269c1de818f1229099609b800484bf04f40024241896a00120dbc20d036e0722116c339087d07ee44581f5805e1ffa0f9c3d5079e2a020f3cd631ad637242e38dc483cb07946ab8d5f0b6e35820f2c1e50b8216ec6b241e5866635620e4cdbb0b7e17146e341b78b7a171c6e04007826e001a04ac0ad042616340dd8deb057246ca003c2bd01da33340f281c9036e001c6eb809512da147c4a3409587d2025425a90f30f1a3ac46f581e581da0af495d80071302207c4ed41c981da270415e8137044a0b5204ac1371f8202520cec1d51a19066e62c8ca903ba2e120cbcced1b9a07745ef419198ee0a120c0c97902ea40220bdc917107e247a0bac36d07c6249a0b4c6910c35059640f802f11b90556536800712650196323806482a70fac4d64143958e055456783db15c5047e57a8dea82370aec3b8406587d20192061d1b903ce030c0648b68822733e45a78191195904162e08d4881fb417c769875681f32b6c33a406d80da4632078c44707ca4242076c13705a503ae0bd8b4c81bf163477a8f712079034614981671ca20aec3e58a730fd9017615d858d00b9033e14b8c98816f3cf480140b18c82112a049c735050501fe017805680fb2d945b084191689004e1328e170026043a03ccc51048e314a009c0131ad901de75a8dea80e30ae48704067814e2ee2032c58d1d6501760678e5080a72ddc02940238a5240bc038806b004602dc1b28f1080b30194412405382a60fe423882f51dba03e41cc851b0d1100be03e802e809b0bbc145402f80ba0454003802f009a22649168053109a1cf437188a710fe370c31988a080a703fc0b4404d805e01740298115000e01dc02c847302a60134134842308e6103c2948ef70c3e0a1c00a8f011f61016603f8077005e01740298115000e1b8c03c8093081e0a1c02c88b900cd016602c80b1148a1cf454a40b187f211c417a8edd01f2184c1cb407f805e01740298115000e01fc0a98fff04d101fe017805d022a001c371807f01272aec3198a9080ff045400386e300ba00bc20791b701fa014c32891891fc217e4309807f152615d46a5407f822a1b8c3198ebf1512046c3f14079944218cc50a4077805e01740298115000e3c2c07f8e5f00ee14a41798627023a09c411686e3152a2a4c25c8a4480ef0454134402f80ba014c003802f1132221c294922d088242c417688a6805f001c0178077054e014c08a817508a603bc6ec872d039101de02e8053000e01dc068819d154d01de01780530b66001c03b811d112e226c5538abb149e37643c78e7115fa01fa03bc00700ee2a9c55e8839149d01de003807714a2065c55f407780a6017429485b3022a001c23b867f0dc605d422980e901d603b420584411bb23b0c19e878d0f1e1e442fc86090bfe18f439d82df1ce23a8c1388afd20261a6c191822d0126159c15281e50f62050c0828a52805f01740298007005e3ffc50f8731154d00be00380fd00ba014c2d980e7033600bc03b811d11da2aea03bc05d000e03f402985b301ce066c017811508ee01dc0788aa7157a102c6ec86850f1a3ac43a28353157a1a1415c8f4d05b60aba03bc00700ba014c08a847715522afc2058dd90d0a1e3415c8eb10e8a1aec87083530b0e08f454f402f822a11dc33f86e302ea114c07480eb01da102c2208dd92416)) (q (ReplayFast.packedGroup 6 0x4dc0528ca8817b2db460f40a9988e30cc1248c3a802f005c045c0050ff2097200bc0170116029401c825d1c5e08fc70b85f50d5211cc5c58c3e802f029400b408b814a001404580a704be2e22045c54f011e033c00280a5017a41e42b982cd0152009c0e081c3011a097435384690872457459a808b1639033e047802720f215cc34b8b350116339a05ec0bd1d92033c06c81dd1be62eb206ccd37048a34fa067c1d7178502f6500824a8153029412e80a908e6153c35440a98c1e00e466781c08037213c00d8cc905622f141268b8c814b160409b80050ff21a940548b390b0204dc05486a5000a41d43fc8039014902a601c86c3259a4152052d1a3187d02565388b928117025404583c907a62b8a04ac3d507c20fa456b408b95da0f7c56c40659a0e2e8a011c64d03f1003601181f50019018e32c8149029a0b0c146401f8bbe033a006c0650046213409c8ead004e051c00f800d029a04040318c3080cb008c44540638962128473786388047008c03180050ff2052c0a3814d16721a94032820d058e133c0458cd11a32074c6c1408b8296051c14d406580c6008c00287f9028e053459c86a502963a7c6168cb1048a072c6ea406384ba008e6fb8004802b00545198a1d000a247c7d2813d0ea628ac51d401d8c8e046a00ac02f123d00461658010800f001c09b802300ca00541b6896d123e25f400e896f24da25c200ac065026e008c003808b014a0054491892100c63a242248dd710921fb200ac00f000e04dc01180650116029400e8975103a00541488dd7021a330c01a8ed305660252052c137000a0b04099908b050208e483c8d12812b001449188fd139e4952045c1370046001c4978015001e001c3fd813708fa375c66188f105660b041f48ce502a90196003806501160db2032c065011704dc6458303007200140458dd7022208945c880d881170d1c25a8441048604dc0118005002a018c4ba825b24da25ca032c137000e008c002896d002a322c6eb811103764414112820f11f5008e00380051d06491c93380e9011600e47e082c9096a110404a80a5191606ec032897100464a9c10882251a05029640e81eb103217e46a04065801e499c94882b3014a01944bb40a584b6001204ac007000a0db412d8930811711f40038095248e022c5c892a7006a00141128326812b003c7418ed324ce00140aa8971103a248c1179291042606ec6458cff058e4962045ce83000e3b4c002802300c6022c3978095124e05d449884470aba202a04ac25d000a322c92b408b9d06491c01d80050202038404a812c80c7008c00a8007000a018c497891702ea491c7e082130b1a0b2425a83051261018e0118015000a3a243f587f11d463b549038063129224841f1834721e612d2031c023000e491c03180071f820b240f184b480470054003836d128e25b415b8647088e491c011891f059225bc1f2917c8047003c4089291191600149238e8306da090c1178ed324b20b1c60d8b911725007600282b71d1208bc3f581bb1675005600e863f002a022c15b83e90045022e00e863f002a251c15b83e50045018e48b891b0d0a0adc0bd401d88fa001c00e806320f605544b8894d0606022a031c303001e208422d916f096a0b04099926d04ba002c00680090cbe001c11c82810c6a181c0c080e918620a5477f85031b950076003847d003a018c83d815512e22534045c92305220afa031c65f24da0b04410825d1cc204cc845845b050208e403187cf001e330c8d580fc80c7003c0808635085e30c414a815a803b003c32f8007000a11f401c8347096a007493682c110420b6473081330232422c167845b08ca20cc2448225080e2b2c14a806301d216047fd8bc9056a24c200ec00f068e12d401c8007000a41ec4b8881d129a13f423f85f90c02084c17d897723e62574086855501ee1ac405e4015800e0db49318926801f0054102801d1f4a49b4007880f000e1972007c02f001e081400e926d1f4a237431f8021a596001200ec2690409005e0028265059a066a007c015102e0594010801705c2003c255801d093e009c34c80a1024208aa010c015004223547d28196804300540178816802f022c05288a5000a005c013834d001e0b9425582e3093e00841fa8f070772160c054818f196a08840af40218116005c255849f0afa30f441b8020814b03bc0f68005014a1574255849f011604220f6c0170a4e0d32077c017004e12bc00a849f011609ba00bc017048203ba0cbc015113903be446801781de203c077800504e2005c0cb855d1025065e255849f0116005c084c57d0041029604580150f9a2382010c4af002a127c04586311b9a214c01c8dae802f09c40778005095e005424f808b0c620d3400784ab00420b8c00e8017050a3bb462d80a50b06449c084822102be07b41418196850b001c25a881f10461ff2141c03910a509c6077808b103503be002808b005e236400a88d50b6212d4257849f0c62003c01082710072040442a81631eda03bc7498c1309ca1f7c0ee869e84e3022c017801511aa16c4257849f04df18c46d94165805e2352045c08b001e007413484b504de05940508271005e0a5c65e800484e3003c00e80a1101e001c3fe8271136243ca138c2e105ca0f041ef86cd100909be1348005069a003c2558021003a127c00b846f0276) (ReplayFast.packedGroup 6 0xe7c023803b00f60d64001825680f71464328866d22550126353861f0d42058c352851900720034090807b06be0e7c0248c1480f701bc353861f0d42058c01c86a50a32003409085f901d2009c2a58d4d00f606b42958003012a0d8c2348c8504262a3445881431bf902566a6802707fe031c460800480f73534353861f0d4218743528519007200340908f9d0cea0bb421d818108d20d8c03d8003058a19f409a407b804e01ea037c519007200340a6843b04ba01bc04a866d0c3e04840dc80470202038405e8661019d025612e814d0c9600e43288dd30a32003404586770a5e149409e812b02f627340c2845b01c21aa485980050d86151c04a4185807219dc297800d029a192c28c825d0a4a05ec09589cd199e04f4829806f087600e40068027039e10240c2406f84ba053432580390ca2374c28c808b00ea01bc0678677035e2ce2067c64d087600e400680270cda187c35381210d4a04040708549017a179420480ce829b09746fc8671053e146401c800d21ae0484667814d216606cc07081cf817a373a0a6c6710d421a9428c8039001a04843538df9053e435c0e7806f044a2cac080814d01c2154423441cf9bf219c414f86a50d4e0d640138c85242a06160a18b6281f310ec01c800d01f206140958366820b073c2e28104839f36942e18d46839b3ccc88e41179afa333a054c1cd0151022621c8413011101a60348117006907360e681cf174d078e01c8ed7179d002e005825c81b303bc5e0802f01b1076e3ba810e839b090c6124163807228e206cc167124901067438041041a076c0e68daf1a62022c06c8dcd02c6011c631822c82c7076c6d78039041a03646e6808b039a34c40b1849d2496360c1248d9280833a1c10681e317a200e404580d917be01040b1849d24962efc1248bc68083022c0238c630081090e1218255048e34e2121cc2b0492308a067c0cf000d064e04c87b720920ba40c941f383e62a6c1f38a7a84830ff490f40ef81de265211cc299225908b66c1824f189108ae3d2874b01361432112cb3d0ce9084e1b98b1516320dc458b420f966200e47f9420984322ada025c04b043e2662030c1370e8e001405380611709057e26b804702bd081602a912124f9007e00f81ec83f3023c2a78e5282930524002808b0c5105263a381f90292448400282211186022c02a41f9800a022c83e41498292046608c8a1a829305242938a168293361c05a8f07142a246450982ff0eda1d7c5268d510faa286201bc59b081e462418d8655006e052489940bd893602f202cc3cf00b107d60c3827e829b2e240024113829a17c4089416982d2139a0f6cb5300090796660800480af015c4a241dd85b20032077c02f11e5036613380ef24fe002401c8ec1011609b4352879f03820362077c1e50aaa077401c8ec1011609b426d879f01dd07ae4a0802f155d079693f800916fe077401c8ec104da022c0f581db03c907ae616808a83cb2efc1238b7083c72ea40e78bdc83bb0774352826683bb49fc00481c100723b045d241d7949600bc49241c98d523d842398b8a836f2ce404541a391620f7c1e48aea82bb0ed4045415b8072497209dc6a5041104ce1ef83e1006901a6034811787d20f5454c408b8072009c08b808b1435048e26c9225248a08b208bc08b022d04660178918822f00bc01c891881db000438e8d4e819f07940db85c3039102f6251835f026502960c28e0c811313cc0894079805e2ac2020cbbf16e2093c5ef400780f202240038040811324fc03cc02f006a10cc01a8041127e015c49f8a8f0132224409c8fc9091e00cc2f68175009608a45dc4041806a00140208fa512de04ec291848f0ea60acc1e0895304220a82020c035000a025c01381a317a100d64b28015805e2ab40028137002a0a5c6458628802b00bc5568005012e04dc9338821058209ec57f8467022e03b412e8b0106da048c00a8239045e09645dd868915e1005e1e48771086a35e2005c137001600e401a82c7008234ec00280170ff100d60058039026e00d400287f919aa34ec0028239008208441254035826e00e4044401783ae01e2005c13700160b1c08c800b026e00e416381d7000a005c3fc80350d4a2ce201ac137000a1bfc00bc137007200d2005c0050ff200e40528e1b216a05740ad91e11f12230c215849d001612d411f8017068a033c05e8b57049e07345b740a5826e029400287471635029609b80a480830104819883319c1075e8458ddb0471003e00790aa83ab003c13541d3801e330a01bc00f006d00ae007802a8337003c28a4197801e19ba0c7c00f1a2d06160078ee28303003c3f2417b801e2d520bac00f138d03ce00780f282cb003c7ef4155801e4aa20a4c00f0a2504f60078f5c8267003c821412b801e3ed2093c00f1d8d04860078e768237003c7734113801e12ca084c4292426074c09540fd8486015a03cc0fd24ca01e207ecc03180a09145ff40f79ba62ce2075cbdf104e2f52052cc7f0009019608988f5030a03aa008c2c70022001202acce300aa36ba00bc01716de019420c8b6a802f073c0ea8bb28007005c01c8845026e001400180a481df03bc07b8247024e305a07bcc19173503be5b681cf03aa091c5d540d9974a033c12380bc815302a406c8d71049e364206cc0a904aa091c6c040cf9a6e2ef40e68d14814b)))) (q (q (q (ReplayFast.packedGroup 6 0x4c632c8cd2825f01d400b411b8046023c0f541199bce005a067c0551e5211647cc40af86ba26d400b406382ea03ba02ac08f023202bc00b80cf0566018c00281bb0236008c00280790cfe015449e928f0f3a0f940ec878d24361cec3b58ac9022604bc1514055800a083494380970e7e1c8c0f081df0aaa053c02a411b800a033c83c81291059018e03180cf01da04a4023406380c6031c0e481f103d203ac07a82330151033e0118063019e03e2031c119015e018c161808d033634d40988197023504c632c82c30fc1046e32c82c300c60a2c0b581a50d92067c08d813100a906960319051011a069413181ca834b038c002419b804607aa0cbc237033505560118228823305f400980f38432031a057c02301e63ddc34580171f3202bc6e1847304e6055408c81cd0046075c00981eb045e13f46bf40af804603cc7bb868b002608640cb81d9000a02bc1139186832f008c91a801706d206cc2048db5173a0ba419441558d16069474040f39eee06dc07981b3002e055401781910b9a06dc17481d881e71a2c139800d01e5055601181b7111603cc0d98b9d0321044e011810912710236496808c802f008c0aa8a87022611f449a887b032e2a1433d80fd142604e47ba92b11f920594019846d01f60acc53c800f002d065e7bb811282ab008c08981551eee2a120aac02302260cec541893500b6290c15a8115027e29f47e480ff1426180c3564017802e05520bec023044d0586159852282ab008c53d411d823a0232077c023011e03ba0a2c023045208642d68d5a80cf008c1b482230136019a098c4d3039501e601180791285044e01181128027008c00940d9804605f48d080d9029902360aa800d0c9a05240a285210b3a166475b82ed0ce214ac2e881970ce202340988161076a42cc0dc416182c208940874155801a19340aa867483b717543a380f683b3008c49b802f151907460e08747001503860a580648047038401140e381c60252055c54f038e07440534095818e02ac04a41d3814e00e206ec7470381000e00180dc820b000c082401f8006007a0e8c0031ea1073e0018a34839b000c84341cb80060aaa0a8c00302a100b6001802c8147000c05141c9800623aa0e0c00316a503ce00180f28373000c0f241b7800647ba0d9c003060106be00190be834b000c7c241a1800607b20cec003172d06560018cfa8323000c6d1418d800635120c2c0031b3905fe00186ae82fb000c591417b80062cb20b1c003188905760018b2e82b7000c6a44159800636220a6c00319e1050e0018d46827b000c5e5413b80062fa209bc00319ed04d60018d3c8257000c5e84121800636b208bc0031af503b60018bf881570764045402980063632011c003022e001401484112242008a014c117024203b400180050022010c419802917f234a40d580ab039a3812076c00302422114106912302b2088407641218006045c1028004822f1d1c032411394fe00bc49a4109805e2a62083c003000a15dc93e406580ca0012080c003200903e60018d9a81ef000c95b40f5800636c2075c0031a510006001800081c7000c56140278006009a070c00319dd033e15a81d68193000c0118e5d0821031e0018d4e817b118c82540a9800633f204ac00319c5015602a9121000649f4002405580060154002408f8006335a046c4cd0225022e0018dae8113000c545407d834210ec044407b80062cc2037c0031b550196001862880c3000c208404980061aaa023c00319310106001927c807b000c5af403980060152008c00318e1002e0118003800604dc12b40038222095c00580030072022c0028011178e00f45ca825304a209145ef8b71198a038c70b403d807a00460028003011600e40088ec102fa426473c8ff3093a3e4466a80a7022e08fc05440118082000c0028011059a315a020c061072a0e4c020808b187e078c59c40418d4a0972008c0031a3a011c697400b800a010400180910212022c005813b009230fc0e8810718b1002e048804100060c7c084800b034a022c01c8011059a09743528c3f16720644769400b8016088a024c0031976022c69982531a3d0106048803d82fa00f4002803920aa0102023c0031a3a072c56f4041800601046b4819d1771006e2d2807d019203aa009c035005e24fa001c0050e8e004c047857320f2095c00d81c3038244842a7808d000608840054003859a000c13b89c9073a471c58984a3093600e417a8341211e03e433a401b8036070c0e084a9003209d200dc039108a06da009c7470026011c12e803903863fac2a78845211e006a023c25d081e11cc0fc401b8116183c01c81c90035009e3a39004804701046a740138072011c024802302b619447ce85f123461b640ed80128047008c03d806f0a220124023803904ba002c30f810f1f1233ac0b88195004e01944794023808e002c0248023007206340ae407b80de012401c800d16a20972037c06f0009008e0248039008e0034083803b1656074c0bf80230ce901be023808b00de088c10d8c2c80df011c00540278116009c01781d7156603d45514049808e39d401c808b0ce219dc325804902c203da024c08b0072043c59e823b0c1d011e12b8e830092011c12e404980de022c01c8e750ce219dc32581ad01ed011e01c861f0d4e1a946758163009211940708e390202) (ReplayFast.packedGroup 6 0xa40dc8031075608b2018c0311be200c4027804b0092090c62180511bd2115c22e84650302334a028c049009e310c01883f1062a00a4025824300a238ec207846b0b0a04940c0843e80a302b40278031062a08bc0258049046e14bc28b80ef21e20174106805122ae11542994051809604a477840298062013c0258049048611b41fb8e3d00a247e46f68c43024a06040148415001e0bdc3eb8bb51f8d014601883f708da013c117804b009208dc116858b07aa086405a85ad028a23bc5fd852f00da1eec05d909702ae172a018c031009208dc0278e91045d00c6027822f0432012411b858d002e0f9c028822d01921bbc3dd85cb0aaa020406d805f00610206048809919e606e2028c017009e08bc0248237078e1dbc3f78dea809f012c02482370192149c1168f0703720f2404c80b5231e1db43b9875f0dee2934173804f0faa08a2027c0d30481012e064804b038a012402780071e0e06e4293822d0792026411b805105ce02a48d740518192012411b804b038a013c0038527045a3c1c0dc805101560f2421080e91e82020438140ab80960714024804f000e3c1c0dc8527045a0d541e48237023618fc05e405180960714024804f000e3c1c0dc8527045a08dc08d863f0386014400b83fd015502f622890228157121c22d8d1105661dc2054c76101031dac8c740518192012c0e28049009e001c78381b90a4e08b41e4809903fa31940c9404f809208dc06485b30412012c0e2811b009e08b421981b907c20264028828f002d01461f0816120c5013e02786e1023206e2025c02f0191012603c8047808e0834067822f00aa01240dc8483009637b411683d52309012e02a80490372011c106830d090611b4067822f0cb20b0c83c8125009608b41ea817b242e0542025d07902622c840dd800480930324023820d019e08bc02a83e1075608b409883f102f5011e02a81390fce09e402a81391bae03bc025830702aa202201dd2b10222043401d800e807b01542d080bd0f4100b632c89af105e3e64092845908be04c490b402b826a04dc016815a805310fc66984ea801b0014006802b0c4200f402380391ae600a2023cec10156010201ec0e31d82002a006c02b0c4200342b6818e805701242bb80a700923c14024800501c6070405f8676804b02a40158025007a000c0be8081014d00f60548175034e05340be402b808e00a401c8025005602a2014c025015200a4023802b8bbe17740014029808e009401580030152176c0458029007a01440ac8191024204ac07a822b051100ae05481ad02e900a6054819f02e9009601480a902ea00ac023803902ee067c01240298152029c008817c804b0094014402b8056011e0be80a8805700ac05485df02f100ae0548393008e00ac2ef85dd139500ae2c0861120ea00aa023c20706320c5419a9097008d02a610880c681030fe40e7801680a3048401e81890151011e01e806f018a03b2012c14d01d6048401e80a900de0314065832b00a2011c076812b0252020407c81f50e361b9c012903302c503ae0a685df0bb6048401e80a9011603d402884e102ea00140da8159051207dc3d187a901d61c643738141004a09f40b1811704c23faa0acc321039e0044712414d8152176407a820101da011c09481ff01f100b60168194826f06640c3814c826b056409a8183026d050e0a1815b064a0632001c351000503360998069001e0332122c315002d04ce09981e507d207a2084c3db03d103360348ded046503065f58109018203345f741098dae2ff2001c003002d008e01181088473008c11c41a9804606a20f9c02303e5012e011804a8413008c10442438046228211fc023192908ee0118ac883af008c0eb423780462afa02bc02300ad01a601180688467008c91a422f80462ada116c023153d08a60118c8881cb008c072422780462f02112c0231739088e01192428443008c8b4421b8046220a109c0231115083e0118a52841b008c5284205804621920fdc023152907c60118a8883db008c50a41eb804629120f4c023151d07960118a8c83c7008c49c41e180462a5a0efc0231535076e0118aa0839b008c52341cb80462a620e4c023154507160118ab08387008c55441b980462a4a0d7c023127905b60118924821f008c49b40c98046250a050c02312890276011893e810b008c50540838046229a00cc023156500262a381c51c26002400c831c808b01142b783930022070c0e040458022002c1c480110192179a008c0850022011404180a080230274042846108b6004204ec3930ade17540e1809d1c36067c07b409d83860402042c16d010a009c0b68387013a02140878dff0a5a06bc0cf81da821f3fcc0b6838f09aa021406e871d021e25fa0d7c5e90ae607020b6c16d035e02141c2820f002307e400841af810a05b426e800b0e3a05e6095803d019601ba0b6c0850071027601180851c3602741c382230371027604e8e1b010a00e403d8382813b386c0428101010a1d1c0bc408587260e240d78ff309ba386c0428061227a1c740e4816d0c4e02742fe416d9fe619cc196816d1bfd072608d81cb021f09b408741b38396046a0d7c393008a3824020401f803e06ba0d2c4f50a560cc4077419b804607ea0cbc023128a00bc5594127824e1f720bac023044505ae1a88016829f07040058e35064d)) (q (ReplayFast.packedGroup 6 0x337c0ec801702a647e417a8bb50fad00b602a802d0c5500ce0118013003200bc0e580010ca200cc01b81970b1a01ec1d780f4806f194402a82c3062a334c1f58c07086e420c8254033806600bc00086510046004c00c81cb006e08649404033805e00043288023033600640e58033006e0c546698a5b082a05ec03980cc806f08cc037403382aa008e0148019005e072c000803d01fa05240d480231ce23cb475180f0804700bc01480190396000401e80fd029200cc0d48023032e19ec3aa87eb0d723d3421884350b0e00dc02681d900a60004423817480a70d742cf8f2300a6211c05c817101ed014e7918e130bcd01361b480170472069404c82f3027a08943828184806f194400b83c1034a19d2019c029003200bc0e58001007a065c33d811b00660f041f781e50132282437887eb2032408410181ef01ad00ce00c802f0396000401e811b0052065c33d847b0b6600cc3f58f2d1d4606a408a91731d7e3fdc0b981bf00de05743ac84bf037a0dac3ae882a806719ec01e804c804700a401780190396000401e80fd0292065c33d819b006e008c3f58033023601360d4901880670fcc2cd86510a52049c1188cd2804700a433d8fff00433a8c0178021039100660478019032e165401781a90d0a3d343f58f2d22e60012010c11b235a00a200cc0011a6a0064000808f0336023408d88ed005201540178f9908be46dc026816901d24ab40e4401980020e8c0c5808f00260e8c03480b5032e027c37780788003023c000401587fa005a000c02f03ae00540118019057600843f7872b0002040c0774001802a075c0118019057600843f7876f000200741e381d9002e0fe403a852d06a201140024023802a02d402a81d70002008c0ec8099006601d429688770e061c243b58767016500ce00081d70046076404c8015016a0e8c113805305e200ca029c0ef044e00040eb802303b2026400a83a3016a084c08e811b005202c40e4840f234200ce09d8b470339008e109811d0236190402a81b700a600a40e48023089603ba011c075010900862ca8b48800300040098001000e015400080070676005405a8479074604e494f8f771eea148c6f380331d5a0f040148455056607a45a380d5022a19fc68083550132102c652819d0f021db40fb907e802b000401080170046077c00a83f1253d005600080150047008400b805700ba008c0eb90af01de059c0cb86470576085403291f90152161c2a14065a15e0764077821500ce001202ec0570042005c02e83f3062a47d44c487a1215e117407791a103ae059c0ec834b0132067202ec02300af00846c3801680430004010805700ba001c29381da80bb0c8402a405780420c8402a81968043015c0eb86470041015e00086b5000e3c1c29381f101320c8409c8223168e3ab40f0810b0cd5012e33d8080803f0f248c740018002007c7bb8028803f012c2d98001003e0cec3ea80d4803f012c10c800108fa007c07e80930272088c02b8e510b1a1fbc3df8ffd1f9222c407f81ec8097000403280171bce019400b80010096046c19d847d003e04e41118dd7015a015c02e80ee80cb012c08d8093000211f419d81390446015c2c6806480af020c02b81fb007630340ed409388660002032c3e70cf627d4002404b827e000604b8055000202a4032811b005e007c15a804b013603ba025c04b0e521d8c04940a9815a02d46f681128003076400088790f79000604b8065005e16cc099821900aa046c2d9801b07f6173c27f800101dd025e00f819700ca046c06880ef012e026e2d9800180ea000204bc01f032e019408d82bb012321ac00b4065803e01940cb8e510fd63a8c0cb801b00523c840024085804a0012040c01b005101e6454800480cb01543268df9043216cc0aa80d88097059c10b820b0b0e47e40e540358b66000200fc01f1eee075a00fc029006a046c00f804b03d60f84032801700aa13f4107822101bd01960eb81eb01320a3a025c01f2076075a00fc029006a046c0eb81cd0dc2303400f8016806b00a40eb833b005e03f401a808480930fdc00b4035867608147e4813904464ac407d800f039a303421981ea803f379c0f5401b800a0046008801f003600d4024401f803e071c03240498022074201ac17f0d1e3cdc030401f81ba00460ba803102fa004400d801f0a9e00d200fc107014e007a01ac74702fd004602580111e0e05f2008c04b0092005c1e783e707ca006c01a85770022378c0e5404b8092005c0258049002e0f3c1ed83e70212149c0f8404980920f040be81750aee00442968bf507360d441b08f788093029c02480970255013e08783df035d0126024813302ea029c027809b0255013e0f283d3215e253a024cfab02f9009e1ea83e103e1006e00d847308ea009c7bf8049078211bc053804b002e002c0ba81ab009d006e2398475004e3dfc02483c108de115c35180a70096005c00d81751e1a013e0d6835080373dfc1e081c1219e013c2f4823d223214b40af801b0345013e0e0901b0181012e1f283db03c9009e23a804b014e009a025c47503a501260248091009600e4027806d804a01460d58174809f012402580910015012e0378049012211d4351802500963c3426b91190382445c86790530365012e19385df02f901260958475014d00c60d58024805301e4064804f045e) (ReplayFast.packedGroup 5 0x4bc00980ef001e05c401540358422008c0058045000e050a011c00b000e008c10e81051ad1008e044800b0046068480d80a28047001c00581e6800f008c003800b006a01bc23683e70075008e01181b101e6001a011c00701de087c02780c6800f00dc00580070072012403083e507a602bc02d40078046001c0774023806e008c03083e500910186005806e800f085406340018002001a017c5b3005d00360068006808b0114003405f834a001a027c5b3047d010e42380068083409c00340398bb2001a008c5d5000d002e002800b02fa177c008802500710046036800b8082013c02181c1009e010c008800a809f02541c68326808301040088e0900150046008838d1c26030a008c0e3028e0044020c1c1071a0182008c0e322322f5c008804f071601042a384d70ba601f40fc404f97ae002a013c027000d005600a8006800300f400083c90a4e016a000c001009d0176000823a80b700040f14057800205b202ac0010b99014e00080a0806301bc1e7803080a3149c003404189ae445a018c3e50395009601280a7071a44840ba80310081009605391211bca0134003802502ea01447bc8be1025e01bc020808707ca0f3c2ea83bb039501362d9817c809300040d7403d8002043a011c023000d0086010800680770124243402f805e022a01bcf07000d00b60038021005900ce08e8006805b009c122802c801f003c0164017848a005a004c14b00110046008814e805f00442c04017869e005a016c349002d009e1f98016804714b400b40218a52005a00cc2f9002d004e0358016801f0c5c00b4007813a000600c800704360084009800100b604e40b281db1f820acc0f08023001e077a011d1391cde046c05b8028801f00840008019000e086c009805b03b604e400781f10b66009c08f80e51bd600a43f7846f0fa61efc243811b0eee018a007c007002600640008f0703be003c011801700aa076c15c8deb0fde1efc0f9886b1dea05bc08d40239bce004a007c0131bce17e400c8007001e07840098f0703be005c02a844303b601dc0098fb7083d003e00c800700263c1c0ef80210002103c317800f00523924313811b0c66005c8d4802c801f1f4c476862d0236076c76e82b90121001e00080130042001c09c80e7021a3f0409680fb001e48ac7bb81dc800f004c293802100021184011801700aa04e40868fc10222471407480fb00be001c328922b00761f440ea4007800e046c06a915f046a07ea016c4fd0241008e232845b147a455a010c0130002016c03f40138036000400c802f0396008c019802d032e046c01480130b1a40843f787bf0cf61fac01082191ffa))) (q (q (ReplayFast.packedGroup 3 0x3b6402b8f55086a017c96187dc8017014402480070016014a004c0510092001c02980090017221408d400980a201241228041001612043c68eb1000e014c006800900523b6402b400b848a014402480e10892110408d8055005a00640524009800609140068021005a005c32887dd007e38341848122800f000c01e80e10066046c00380510036011c02d8009061e1db42878c7d0faa0152004c007002a4a7a003c01b0052000c070803302360124224803d000212043c78ea320d60012001c005001e013401b804502ea001c0058003035604bc009839b02020044004803080270094007c0070016008c022803502d6) (ReplayFast.packedGroup 2 0x46a005c00300020024013803d00a201241eb87911f661e3c751878d1d62111c00380531d123d544428057086a046c02f800d0fba4b0c014400180060002004c00900b6000c01e800700a6007c3b787ef009601c2004c003000e014c01e8051009200241eb84470f1a1e3c3c88eb11d463ecc005800d0052)) (q (ReplayFast.packedGroup 1 0xc01e800700a6002c02d8001003a015a000c003007a002c02d835500020024003805300ba165481586ef078a012402580152046016431f80ef0086) (ReplayFast.packedGroup 0 0x3801b005200240028003005e0002004c55b0001001e001803c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27164 : (runProg 6 (evenMask 217) (s27164,get4 s27164 0) p27164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h32 h46 h64 h72 h76 h78 h79 h86 h87 h92 h93 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have good : Claims4 f s27164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4152 u32 32) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1167 23),(R Z5504 u86 86),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2097 u72 72),(R Z7175 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2958⟩,⟨⟨(R u65 Z221 65),(R Z4560 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z5757 u32 32),Z1371,Z1371⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z510 u78 78),(R (R Z5090 u78 78) u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1778,Z5864,Z1778,Z1778⟩,⟨Z2647,(R Z7568 u92 92),Z2647,Z2647⟩,Z3420⟩,⟨⟨Z994,(R Z5321 u86 86),Z994,Z994⟩,⟨Z1972,(R Z6928 u16 16),Z1972,Z1972⟩,⟨(R Z2784 u86 86),Z7728,(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,(R Z5615 u32 32),Z1245,Z1245⟩,⟨Z2201,Z7225,Z2201,Z2201⟩,Z2985⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4582 u32 32),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5773 u32 32),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u113 Z2510 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3191⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5124 u78 78),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1837,(R (R Z6446 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2667,(R Z7597 u30 30),Z2667,Z2667⟩,Z3528⟩,⟨⟨Z1018,Z5414,Z1018,Z1018⟩,⟨Z1995,Z6963,Z1995,Z1995⟩,⟨Z2821,(R Z7778 u30 30),Z2821,Z2821⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4358 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1306 u93 93),Z5652,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2243 43),(R Z7261 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u8 Z357 8),Z4668,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u79 Z1608 79),Z5789,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2528 49),(R Z7425 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3248⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5154 u32 32) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R Z6730 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R Z7650 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3595⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5452 u86 86),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2049,(R (R Z6992 u30 30) u92 92),Z2049,Z2049⟩,⟨Z2852,Z7837,Z2852,Z2852⟩,Z3830⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4468,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨(R u109 Z2324 109),(R Z7312 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3067⟩,⟨⟨(R u65 Z437 65),Z4712,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5827,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7459 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3337⟩,⟨⟨Z933,(R Z5181 u78 78),Z933,Z933⟩,⟨(R u109 Z1925 109),(R (R Z6868 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2754,Z7679,Z2754,Z2754⟩,Z3671⟩,⟨⟨(R Z1119 u30 30),(R Z5482 u86 86),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u8 Z2065 8),(R Z7054 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2885,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4166 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1172 23),(R Z5508 u86 86),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R Z2101 u72 72),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2963⟩,⟨⟨(R u65 Z231 65),(R Z4568 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z5761 u32 32),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R Z2483 u108 108) u111 111),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R Z5095 u78 78) u86 86),(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨Z1782,Z5868,Z1782,Z1782⟩,⟨Z2651,Z7574,Z2651,Z2651⟩,Z3455⟩,⟨⟨Z999,(R Z5326 u86 86),Z999,Z999⟩,⟨Z1982,Z6934,Z1982,Z1982⟩,⟨Z2792,(R (R Z7736 u30 30) u92 92),Z2792,Z2792⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4320 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5626,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2205 u108 108),Z7234,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z2989⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4588 u32 32),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5777 u32 32),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u79 Z758 79),(R Z5130 u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1853,(R (R Z6490 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2671,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2671,Z2671⟩,Z3539⟩,⟨⟨Z1025,(R Z5435 u86 86),Z1025,Z1025⟩,⟨Z2018,(R (R Z6970 u64 64) u128 128),Z2018,Z2018⟩,⟨(R Z2835 u87 87),(R Z7784 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,(R Z5666 u32 32),Z1311,Z1311⟩,⟨(R u43 Z2248 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u8 Z365 8),Z4680,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1654,Z5797,Z1654,Z1654⟩,⟨(R u49 Z2532 49),(R Z7434 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1884 u108 108),(R Z6775 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2718 113),(R Z7655 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3632⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5466 u32 32) u86 86),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u8 Z2053 8),(R Z7001 u30 30),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2861 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4476 u32 32),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1351,Z5699,Z1351,Z1351⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7320 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R Z3077 u64 64)⟩,⟨⟨Z459,Z4720,Z459,Z459⟩,⟨Z1742,Z5837,Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z7484,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3359⟩,⟨⟨Z960,(R Z5185 u78 78),Z960,Z960⟩,⟨Z1943,(R (R Z6900 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2759,(R (R Z7684 u64 64) u128 128),Z2759,Z2759⟩,Z3677⟩,⟨⟨(R u23 Z1154 23),(R Z5486 u86 86),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u8 Z2069 8),(R Z7086 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2891 u128 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4174 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5595,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7193 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2973⟩,⟨⟨Z247,(R Z4574 u32 32),Z247,Z247⟩,⟨Z1417,(R Z5765 u32 32),Z1417,Z1417⟩,⟨(R u49 Z2490 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R Z5099 u78 78) u86 86),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u43 Z1802 43),Z5872,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2659,(R Z7579 u30 30),Z2659,Z2659⟩,Z3491⟩,⟨⟨Z1003,(R Z5374 u32 32),Z1003,Z1003⟩,⟨Z1987,Z6942,Z1987,Z1987⟩,⟨(R u23 Z2802 23),(R Z7764 u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4330 u32 32) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1267 29),Z5631,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2213 43),(R Z7239 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2993⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z4626,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5781 u32 32),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2519 113),Z7412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3209⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R Z5136 u78 78),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1862,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1862,Z1862⟩,⟨Z2675,(R (R Z7629 u64 64) u128 128),Z2675,Z2675⟩,Z3560⟩,⟨⟨Z1034,(R Z5441 u86 86),Z1034,Z1034⟩,⟨Z2029,Z6974,Z2029,Z2029⟩,⟨(R Z2839 u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4444,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,(R Z5670 u32 32),Z1321,Z1321⟩,⟨(R u45 Z2311 45),(R Z7296 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4696,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5810,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3317⟩,⟨⟨Z894,(R Z5166 u78 78),Z894,Z894⟩,⟨(R Z1889 u108 108),Z6823,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2726 113),Z7667,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3639⟩,⟨⟨Z1101,(R (R Z5470 u32 32) u86 86),Z1101,Z1101⟩,⟨Z2057,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2057,Z2057⟩,Z2867,Z3861⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4492,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1355 u92 92),Z5703,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2360 109),(R Z7324 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z480 u12 12),(R Z5076 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1755,Z5853,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7503 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3393⟩,⟨⟨(R Z985 u87 87),(R Z5189 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1955,(R (R Z6916 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2768,(R Z7693 u92 92),Z2768,Z2768⟩,Z3686⟩,⟨⟨(R u23 Z1158 23),(R Z5495 u86 86),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2080,(R Z7119 u30 30),Z2080,Z2080⟩,(R u113 Z2928 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4182 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5611 u32 32),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2175,Z7216,Z2175,Z2175⟩,Z2979⟩,⟨⟨(R u8 Z262 8),(R Z4578 u32 32),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5769 u32 32),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z5117 u32 32) u78 78),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u107 Z1819 107),Z6086,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2663,(R (R Z7587 u64 64) u128 128),Z2663,Z2663⟩,Z3498⟩,⟨⟨Z1007,(R Z5380 u32 32),Z1007,Z1007⟩,⟨Z1991,Z6959,Z1991,Z1991⟩,⟨Z2815,(R Z7772 u30 30),Z2815,Z2815⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4344 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1301 u93 93),Z5646,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2232 107),(R (R Z7248 u30 30) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2997⟩,⟨⟨(R u79 Z344 79),Z4644,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5785 u32 32),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u49 Z2524 49),Z7421,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R (R Z5150 u32 32) u78 78),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1867,Z6658,Z1867,Z1867⟩,⟨(R u49 Z2682 49),Z7641,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩,⟨⟨(R Z1041 u92 92),(R Z5448 u86 86),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z2044 u111 111),(R (R Z6981 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2844,(R (R Z7829 u64 64) u128 128),Z2844,Z2844⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1330 u30 30),Z5681,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2316 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4704,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1678,Z5819,Z1678,Z1678⟩,⟨(R u113 Z2556 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩,⟨⟨Z924,(R Z5171 u78 78),Z924,Z924⟩,⟨(R u45 Z1899 45),(R Z6849 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2743,Z7674,Z2743,Z2743⟩,Z3661⟩,⟨⟨Z1108,(R Z5476 u86 86),Z1108,Z1108⟩,⟨Z2061,(R (R Z7026 u64 64) u128 128),Z2061,Z2061⟩,Z2873,Z3873⟩⟩,⟨⟨⟨Z194,Z4500,Z194,Z194⟩,⟨Z1360,(R Z5753 u32 32),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7330 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3105⟩,⟨⟨(R u76 Z489 76),(R Z5083 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1771,Z5859,Z1771,Z1771⟩,⟨Z2634,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2634,Z2634⟩,Z3412⟩,⟨⟨Z990,(R Z5314 u86 86),Z990,Z990⟩,⟨(R Z1965 u46 46),(R Z6920 u16 16),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2777,(R Z7703 u30 30),Z2777,Z2777⟩,Z3712⟩,⟨⟨(R u23 Z1162 23),(R Z5500 u86 86),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2087,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2087,Z2087⟩,Z2946,(R Z4140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4157 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1168 23),(R Z5505 u86 86),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2098 u72 72),(R Z7177 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2959⟩,⟨⟨(R u65 Z225 65),(R Z4562 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1385,(R Z5758 u32 32),Z1385,Z1385⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7344 u16 16) u30 30),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u43 Z528 43),(R (R (R Z5092 u32 32) u78 78) u86 86),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1779,Z5865,Z1779,Z1779⟩,⟨Z2648,(R Z7569 u30 30),Z2648,Z2648⟩,Z3451⟩,⟨⟨Z996,(R Z5322 u86 86),Z996,Z996⟩,⟨Z1975,(R Z6930 u16 16),Z1975,Z1975⟩,⟨(R Z2785 u86 86),(R (R Z7729 u64 64) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5616 u32 32),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2202 u108 108),Z7227,(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z2986⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4583 u32 32),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5774 u32 32),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u113 Z2511 113),(R Z7388 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3201⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5126 u78 78),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1840,(R Z6458 u30 30),Z1840,Z1840⟩,⟨Z2668,(R Z7598 u30 30),Z2668,Z2668⟩,Z3531⟩,⟨⟨Z1019,Z5417,Z1019,Z1019⟩,⟨Z1996,Z6964,Z1996,Z1996⟩,⟨Z2827,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2827,Z2827⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R Z5663 u32 32),Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R Z7263 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u8 Z359 8),Z4672,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u79 Z1617 79),Z5790,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u49 Z2529 49),Z7430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3250⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5155 u32 32) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z6747 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3596⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5453 u86 86),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2050,(R Z6997 u92 92),Z2050,Z2050⟩,⟨Z2853,(R (R Z7839 u64 64) u128 128),Z2853,Z2853⟩,Z3831⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4473 u32 32),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1342,Z5694,Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R Z7316 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5828,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3351⟩,⟨⟨(R Z934 u86 86),(R Z5182 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1930 109),(R (R Z6873 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2755,(R (R Z7681 u64 64) u128 128),Z2755,Z2755⟩,Z3672⟩,⟨⟨(R u23 Z1149 23),(R Z5483 u86 86),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2066,(R Z7055 u16 16),Z2066,Z2066⟩,(R Z2887 u128 128),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4168 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1173 23),(R Z5588 u32 32),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7190,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2965⟩,⟨⟨(R u65 Z232 65),(R Z4570 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5762 u32 32),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R Z7358 u16 16) u92 92),(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R (R Z2484 u108 108) u111 111) u128 128)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R Z5096 u78 78) u86 86),(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1784,Z5869,Z1784,Z1784⟩,⟨Z2652,Z7576,Z2652,Z2652⟩,Z3456⟩,⟨⟨Z1000,(R Z5342 u32 32),Z1000,Z1000⟩,⟨Z1983,Z6935,Z1983,Z1983⟩,⟨Z2795,(R (R Z7739 u30 30) u92 92),Z2795,Z2795⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4322 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5628,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2206,Z7236,Z2206,Z2206⟩,Z2990⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z4589,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5778 u32 32),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u79 Z764 79),(R Z5133 u78 78),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1856,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1856,Z1856⟩,⟨Z2672,(R (R Z7611 u64 64) u128 128),Z2672,Z2672⟩,Z3540⟩,⟨⟨Z1027,(R Z5438 u86 86),Z1027,Z1027⟩,⟨Z2020,Z6971,Z2020,Z2020⟩,⟨(R Z2836 u87 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4424,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,(R Z5667 u32 32),Z1315,Z1315⟩,⟨(R u43 Z2250 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u8 Z366 8),Z4684,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1659,Z5798,Z1659,Z1659⟩,⟨(R u113 Z2549 113),(R Z7435 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1885 u108 108),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7656 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3633⟩,⟨⟨Z1096,(R (R Z5467 u32 32) u86 86),Z1096,Z1096⟩,⟨Z2054,(R Z7003 u30 30),Z2054,Z2054⟩,⟨(R Z2864 u64 64),(R (R Z7848 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4484,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1352,Z5700,Z1352,Z1352⟩,⟨(R u109 Z2356 109),(R Z7321 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨Z1745,Z5838,Z1745,Z1745⟩,⟨(R u113 Z2613 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3375⟩,⟨⟨Z971,(R Z5186 u78 78),Z971,Z971⟩,⟨Z1946,Z6904,Z1946,Z1946⟩,⟨Z2760,(R (R Z7686 u64 64) u128 128),Z2760,Z2760⟩,Z3680⟩,⟨⟨(R u23 Z1155 23),(R Z5487 u86 86),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2076,Z7092,Z2076,Z2076⟩,(R Z2892 u128 128),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1205 23),(R Z5608 u32 32),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7200,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2975⟩,⟨⟨(R u8 Z249 8),(R Z4575 u32 32),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1422,(R Z5766 u32 32),Z1422,Z1422⟩,⟨(R u49 Z2495 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,(R (R Z5100 u78 78) u86 86),Z618,Z618⟩,⟨(R u43 Z1804 43),(R Z6037 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2660,Z7580,Z2660,Z2660⟩,Z3493⟩,⟨⟨Z1004,(R Z5376 u32 32),Z1004,Z1004⟩,⟨Z1988,Z6944,Z1988,Z1988⟩,⟨(R u23 Z2806 23),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4331 u32 32) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,Z5643,Z1278,Z1278⟩,⟨(R u43 Z2214 43),Z7244,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2994⟩,⟨⟨(R u8 Z307 8),Z4628,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1572,(R Z5782 u32 32),Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R Z7413 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z5137 u78 78),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨Z1863,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1863,Z1863⟩,⟨Z2676,(R (R Z7632 u64 64) u128 128),Z2676,Z2676⟩,Z3570⟩,⟨⟨(R Z1037 u92 92),(R Z5442 u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2032,Z6975,Z2032,Z2032⟩,⟨Z2840,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2840,Z2840⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4448,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5671 u32 32),Z1322,Z1322⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7297 u16 16) u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4698,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5813,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3321⟩,⟨⟨Z905,(R Z5168 u78 78),Z905,Z905⟩,⟨Z1890,(R (R Z6828 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2731,Z7669,Z2731,Z2731⟩,Z3641⟩,⟨⟨Z1102,(R (R Z5471 u32 32) u86 86),Z1102,Z1102⟩,⟨(R u8 Z2058 8),Z7016,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2869,Z3863⟩⟩,⟨⟨⟨Z183,Z4494,Z183,Z183⟩,⟨(R Z1356 u92 92),Z5704,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7325 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z483 u12 12),(R (R Z5078 u32 32) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1756,Z5854,Z1756,Z1756⟩,⟨Z2626,(R (R Z7511 u64 64) u128 128),Z2626,Z2626⟩,Z3395⟩,⟨⟨Z986,(R Z5190 u78 78),Z986,Z986⟩,⟨Z1956,(R Z6917 u16 16),Z1956,Z1956⟩,⟨Z2771,(R Z7695 u92 92),Z2771,Z2771⟩,Z3688⟩,⟨⟨(R u23 Z1159 23),(R Z5497 u86 86),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2081,Z7125,Z2081,Z2081⟩,(R u113 Z2934 113),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4184 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1213 8),(R Z5612 u32 32),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2176 u46 46),(R Z7217 u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z2982⟩,⟨⟨(R u8 Z263 8),(R Z4579 u32 32),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1477 29),(R Z5770 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5118 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u107 Z1827 107),Z6089,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,(R Z7593 u92 92),Z2664,Z2664⟩,Z3505⟩,⟨⟨Z1008,Z5404,Z1008,Z1008⟩,⟨Z1992,Z6960,Z1992,Z1992⟩,⟨Z2816,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2816,Z2816⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4350 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1302 u93 93),Z5648,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2233 107),(R Z7253 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2998⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4652,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 Z1590 23),(R Z5786 u32 32),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2525 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z813 79),(R (R Z5151 u32 32) u78 78),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1869,(R (R Z6686 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u49 Z2686 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3589⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z5449 u86 86),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R Z2046 u111 111),(R Z6983 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2846,Z7833,Z2846,Z2846⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1338,Z5683,Z1338,Z1338⟩,⟨(R u109 Z2317 109),(R Z7307 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4706,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5823,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7454 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩,⟨⟨(R Z930 u86 86),(R Z5174 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1913,(R Z6850 u30 30),Z1913,Z1913⟩,⟨Z2748,Z7675,Z2748,Z2748⟩,Z3665⟩,⟨⟨Z1111,(R Z5477 u86 86),Z1111,Z1111⟩,⟨(R u8 Z2062 8),Z7032,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2876,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4554 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1361,(R Z5754 u32 32),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z499 76),(R Z5084 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1772,Z5861,Z1772,Z1772⟩,⟨Z2639,(R Z7534 u30 30),Z2639,Z2639⟩,Z3415⟩,⟨⟨Z991,(R Z5315 u86 86),Z991,Z991⟩,⟨(R Z1967 u46 46),(R (R Z6923 u16 16) u30 30),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2781,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2781,Z2781⟩,Z3713⟩,⟨⟨(R u23 Z1163 23),(R Z5501 u86 86),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2089,Z7160,Z2089,Z2089⟩,Z2947,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1170 23),(R Z5506 u86 86),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R Z2099 u72 72),(R (R Z7178 u16 16) u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2960⟩,⟨⟨(R u65 Z226 65),(R Z4564 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5759 u32 32),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7349 u16 16),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u43 Z532 43),(R (R Z5093 u78 78) u86 86),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1780,Z5866,Z1780,Z1780⟩,⟨Z2649,Z7570,Z2649,Z2649⟩,Z3452⟩,⟨⟨Z997,(R Z5324 u86 86),Z997,Z997⟩,⟨Z1980,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1980,Z1980⟩,⟨(R Z2786 u86 86),(R (R Z7732 u64 64) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4268,Z35,Z35⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5622,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z2203 u108 108),(R Z7228 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z2987⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4584 u32 32),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5775 u32 32),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2512 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3202⟩,⟨⟨(R u79 Z752 79),(R (R Z5128 u32 32) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1849,Z6462,Z1849,Z1849⟩,⟨Z2669,(R Z7599 u30 30),Z2669,Z2669⟩,Z3533⟩,⟨⟨Z1021,(R Z5431 u86 86),Z1021,Z1021⟩,⟨Z2006,Z6967,Z2006,Z2006⟩,⟨Z2830,(R Z7782 u30 30),Z2830,Z2830⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,(R Z5664 u32 32),Z1309,Z1309⟩,⟨(R u43 Z2245 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u8 Z360 8),Z4674,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5791,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z7432,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5156 u32 32) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R Z6763 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z7653 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3613⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5464 u32 32) u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2051,(R Z6999 u92 92),Z2051,Z2051⟩,⟨Z2856,(R (R Z7841 u64 64) u128 128),Z2856,Z2856⟩,Z3848⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4474 u32 32),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1343,Z5695,Z1343,Z1343⟩,⟨(R u109 Z2326 109),(R Z7317 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5830,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3352⟩,⟨⟨Z936,(R Z5183 u78 78),Z936,Z936⟩,⟨(R u109 Z1931 109),(R (R Z6883 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2756,Z7682,Z2756,Z2756⟩,Z3674⟩,⟨⟨(R u23 Z1151 23),(R Z5484 u86 86),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u8 Z2067 8),(R Z7056 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2888 u128 128),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4170 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,Z5593,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7191,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2970⟩,⟨⟨(R u65 Z237 65),(R Z4572 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1412 u75 75),(R Z5763 u32 32),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R Z5097 u78 78) u86 86),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u43 Z1789 43),Z5870,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2653,(R (R Z7577 u64 64) u128 128),Z2653,Z2653⟩,Z3458⟩,⟨⟨Z1001,Z5348,Z1001,Z1001⟩,⟨Z1985,(R Z6936 u92 92),Z1985,Z1985⟩,⟨(R u23 Z2796 23),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4324 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5629,Z1254,Z1254⟩,⟨(R u43 Z2210 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2991⟩,⟨⟨Z300,Z4606,Z300,Z300⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5779 u32 32),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2517 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R Z5134 u78 78),(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨Z1858,(R Z6578 u30 30),Z1858,Z1858⟩,⟨Z2673,Z7614,Z2673,Z2673⟩,Z3543⟩,⟨⟨Z1028,(R Z5439 u86 86),Z1028,Z1028⟩,⟨Z2021,(R Z6972 u92 92),Z2021,Z2021⟩,⟨(R Z2837 u87 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3810⟩⟩,⟨⟨⟨Z87,(R Z4430 u32 32),Z87,Z87⟩,⟨Z1316,(R Z5668 u32 32),Z1316,Z1316⟩,⟨(R u45 Z2309 45),(R Z7294 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u8 Z369 8),Z4688,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1665,Z5799,Z1665,Z1665⟩,⟨(R u113 Z2550 113),Z7440,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1887 u108 108),(R (R Z6792 u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2720 113),(R Z7658 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3635⟩,⟨⟨Z1098,(R (R Z5468 u32 32) u86 86),Z1098,Z1098⟩,⟨Z2055,(R Z7005 u30 30),Z2055,Z2055⟩,⟨(R Z2865 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨Z177,Z4488,Z177,Z177⟩,⟨Z1353,Z5701,Z1353,Z1353⟩,⟨(R u109 Z2357 109),(R (R Z7322 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3080⟩,⟨⟨Z477,(R (R Z5073 u78 78) u86 86),Z477,Z477⟩,⟨Z1746,Z5843,Z1746,Z1746⟩,⟨(R u113 Z2614 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3378⟩,⟨⟨(R Z983 u87 87),(R Z5187 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1949,Z6905,Z1949,Z1949⟩,⟨Z2762,(R (R Z7687 u64 64) u128 128),Z2762,Z2762⟩,Z3682⟩,⟨⟨(R u23 Z1156 23),(R Z5492 u86 86),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2077,(R Z7109 u30 30),Z2077,Z2077⟩,(R u49 Z2902 49),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4178 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5609 u32 32),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7201 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2976⟩,⟨⟨(R u8 Z258 8),(R Z4576 u32 32),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1428,(R Z5767 u32 32),Z1428,Z1428⟩,⟨(R u49 Z2496 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5101 u78 78) u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u107 Z1815 107),Z6074,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,Z7584,Z2661,Z2661⟩,Z3495⟩,⟨⟨Z1005,(R Z5377 u32 32),Z1005,Z1005⟩,⟨Z1989,(R (R Z6945 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u23 Z2807 23),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4332 u32 32) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1283,Z5644,Z1283,Z1283⟩,⟨(R u43 Z2222 43),Z7246,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2995⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4632,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5783 u32 32),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2522,(R Z7414 u30 30),Z2522,Z2522⟩,Z3211⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R Z5148 u32 32) u78 78),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1864,Z6630,Z1864,Z1864⟩,⟨Z2677,(R Z7633 u92 92),Z2677,Z2677⟩,Z3575⟩,⟨⟨(R Z1039 u92 92),(R (R Z5444 u32 32) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2041,Z6978,Z2041,Z2041⟩,⟨Z2841,(R (R Z7822 u64 64) u128 128),Z2841,Z2841⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4452,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,Z5676,Z1323,Z1323⟩,⟨(R u109 Z2314 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u8 Z376 8),Z4700,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5816,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7449 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩,⟨⟨Z906,(R Z5169 u78 78),Z906,Z906⟩,⟨(R u45 Z1892 45),(R Z6842 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R (R Z7672 u64 64) u128 128),Z2734,Z2734⟩,Z3653⟩,⟨⟨Z1105,(R (R Z5472 u32 32) u86 86),Z1105,Z1105⟩,⟨(R u8 Z2059 8),(R (R Z7021 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2870,Z3866⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4496,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1357 u92 92),Z5705,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7327 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z484,(R Z5079 u78 78),Z484,Z484⟩,⟨Z1768,Z5855,Z1768,Z1768⟩,⟨Z2628,(R Z7513 u30 30),Z2628,Z2628⟩,Z3397⟩,⟨⟨(R Z988 u87 87),(R Z5191 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1959,(R Z6918 u16 16),Z1959,Z1959⟩,⟨Z2772,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2772,Z2772⟩,Z3708⟩,⟨⟨(R u23 Z1160 23),(R Z5498 u86 86),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2083,(R Z7134 u92 92),Z2083,Z2083⟩,(R u113 Z2937 113),(R (R Z4130 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4186 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1217 8),(R Z5613 u32 32),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2177 u46 46),(R Z7218 u30 30),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z2983⟩,⟨⟨Z267,(R Z4580 u32 32),Z267,Z267⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5771 u32 32),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u113 Z2508 113),(R Z7379 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5119 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u107 Z1828 107),(R Z6270 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2665,(R Z7595 u92 92),Z2665,Z2665⟩,Z3506⟩,⟨⟨Z1009,Z5412,Z1009,Z1009⟩,⟨Z1993,(R Z6961 u92 92),Z1993,Z1993⟩,⟨Z2818,(R Z7776 u30 30),Z2818,Z2818⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4352 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,Z5649,Z1304,Z1304⟩,⟨(R u107 Z2238 107),(R Z7255 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨(R u8 Z354 8),Z4656,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u79 Z1604 79),(R Z5787 u32 32),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2526 49),Z7423,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z822 76),(R (R Z5152 u32 32) u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1870,(R (R Z6710 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u49 Z2687 49),(R (R Z7643 u30 30) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3591⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z5450 u86 86),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R Z2047 u111 111),Z6988,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2847,Z7834,Z2847,Z2847⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1339,Z5684,Z1339,Z1339⟩,⟨(R u109 Z2322 109),(R Z7308 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047⟩,⟨⟨(R u1 Z411 1),Z4708,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5825,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7455 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩,⟨⟨(R Z931 u86 86),(R Z5177 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u109 Z1918 109),(R Z6851 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2749,(R (R Z7677 u64 64) u128 128),Z2749,Z2749⟩,Z3668⟩,⟨⟨Z1114,(R Z5479 u86 86),Z1114,Z1114⟩,⟨Z2063,(R (R Z7033 u64 64) u128 128),Z2063,Z2063⟩,Z2879,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4556 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,(R Z5755 u32 32),Z1362,Z1362⟩,⟨Z2435,(R Z7339 u16 16),Z2435,Z2435⟩,(R u45 Z3113 45)⟩,⟨⟨(R u76 Z500 76),(R Z5087 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1774,Z5862,Z1774,Z1774⟩,⟨Z2645,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2645,Z2645⟩,Z3417⟩,⟨⟨Z992,(R (R Z5317 u32 32) u86 86),Z992,Z992⟩,⟨(R Z1969 u46 46),(R Z6925 u16 16),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R Z2782 u86 86),(R (R Z7711 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3715⟩,⟨⟨(R u23 Z1164 23),(R Z5502 u86 86),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2092,(R (R Z7162 u64 64) u128 128),Z2092,Z2092⟩,Z2949,(R Z4144 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4164 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1171 23),(R Z5507 u86 86),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R Z2100 u72 72),(R Z7184 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2962⟩,⟨⟨(R u65 Z227 65),(R Z4566 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5760 u32 32),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u76 Z602 76),(R (R Z5094 u78 78) u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1781,Z5867,Z1781,Z1781⟩,⟨Z2650,Z7571,Z2650,Z2650⟩,Z3454⟩,⟨⟨Z998,(R Z5325 u86 86),Z998,Z998⟩,⟨Z1981,Z6933,Z1981,Z1981⟩,⟨Z2787,(R (R Z7734 u30 30) u92 92),Z2787,Z2787⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4276 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5624,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z2204 u108 108),(R Z7229 u30 30),(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z2988⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4586 u32 32),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1558,(R Z5776 u32 32),Z1558,Z1558⟩,⟨(R u113 Z2513 113),(R Z7393 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3203⟩,⟨⟨(R u79 Z753 79),(R Z5129 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1850,Z6470,Z1850,Z1850⟩,⟨Z2670,(R Z7601 u30 30),Z2670,Z2670⟩,Z3536⟩,⟨⟨Z1022,(R (R Z5433 u32 32) u86 86),Z1022,Z1022⟩,⟨Z2017,Z6969,Z2017,Z2017⟩,⟨Z2834,(R Z7783 u30 30),Z2834,Z2834⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4364 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,(R Z5665 u32 32),Z1310,Z1310⟩,⟨(R u43 Z2247 43),Z7288,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z363 8),Z4676,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1653,Z5792,Z1653,Z1653⟩,⟨(R u49 Z2531 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,(R Z6766 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R Z7654 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3620⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R Z5465 u32 32) u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2052,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2052,Z2052⟩,⟨Z2859,Z7843,Z2859,Z2859⟩,Z3849⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4475 u32 32),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1350,Z5698,Z1350,Z1350⟩,⟨(R u109 Z2327 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3076⟩,⟨⟨(R Z455 u75 75),Z4718,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1731,Z5835,Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3357⟩,⟨⟨(R u23 Z941 23),(R Z5184 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u109 Z1936 109),(R Z6892 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2757,Z7683,Z2757,Z2757⟩,Z3675⟩,⟨⟨(R u23 Z1152 23),(R Z5485 u86 86),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u8 Z2068 8),(R Z7065 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2890 u128 128),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4172 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1202 23),Z5594,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2971⟩,⟨⟨(R u65 Z239 65),(R Z4573 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1415,(R Z5764 u32 32),Z1415,Z1415⟩,⟨(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R Z7362 u16 16) u30 30),(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R Z5098 u78 78) u86 86),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R u43 Z1792 43),Z5871,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2654,(R Z7578 u92 92),Z2654,Z2654⟩,Z3488⟩,⟨⟨Z1002,Z5359,Z1002,Z1002⟩,⟨Z1986,(R Z6937 u30 30),Z1986,Z1986⟩,⟨(R u23 Z2797 23),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4329 u32 32) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5630,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 Z2212 43),(R Z7238 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2992⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4608,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5780 u32 32),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2518 113),Z7411,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R Z5135 u78 78),(R (R u79 (R Z773 u75 75) 79) u111 111),(R (R u79 (R Z773 u75 75) 79) u111 111)⟩,⟨Z1859,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1859,Z1859⟩,⟨Z2674,Z7628,Z2674,Z2674⟩,Z3553⟩,⟨⟨Z1031,(R Z5440 u86 86),Z1031,Z1031⟩,⟨Z2028,(R Z6973 u30 30),Z2028,Z2028⟩,⟨(R Z2838 u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4432 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1317,(R Z5669 u32 32),Z1317,Z1317⟩,⟨(R u45 Z2310 45),(R Z7295 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u8 Z372 8),Z4694,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1672 u92 92),Z5807,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2551 113),Z7442,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z883,(R Z5165 u78 78),Z883,Z883⟩,⟨(R Z1888 u108 108),(R (R Z6805 u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2725 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3637⟩,⟨⟨Z1099,(R (R Z5469 u32 32) u86 86),Z1099,Z1099⟩,⟨(R u8 Z2056 8),(R Z7006 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2866 u64 64),Z3860⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4490,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1354 u92 92),Z5702,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z478,(R Z5075 u78 78),Z478,Z478⟩,⟨Z1754,Z5852,Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7489,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3392⟩,⟨⟨(R Z984 u87 87),(R Z5188 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1953,Z6913,Z1953,Z1953⟩,⟨Z2763,(R (R Z7688 u30 30) u92 92),Z2763,Z2763⟩,Z3684⟩,⟨⟨(R u23 Z1157 23),(R Z5494 u86 86),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2078,(R (R Z7117 u64 64) u128 128),Z2078,Z2078⟩,(R u113 Z2924 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4180 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1208 23),(R Z5610 u32 32),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2155,Z7215,Z2155,Z2155⟩,Z2978⟩,⟨⟨(R u8 Z261 8),(R Z4577 u32 32),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5768 u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u49 Z2505 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z5115 u78 78),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u107 Z1818 107),Z6078,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,Z7586,Z2662,Z2662⟩,Z3496⟩,⟨⟨Z1006,(R Z5378 u32 32),Z1006,Z1006⟩,⟨Z1990,(R Z6950 u30 30),Z1990,Z1990⟩,⟨Z2808,(R Z7770 u30 30),Z2808,Z2808⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1284,Z5645,Z1284,Z1284⟩,⟨(R u43 Z2225 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2996⟩,⟨⟨(R u79 Z341 79),Z4636,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u29 Z1585 29),(R Z5784 u32 32),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2523 49),Z7419,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R (R Z5149 u32 32) u78 78),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1866,Z6638,Z1866,Z1866⟩,⟨Z2681,Z7639,Z2681,Z2681⟩,Z3582⟩,⟨⟨(R Z1040 u92 92),(R Z5446 u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2043 u111 111),Z6980,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2843,(R (R Z7826 u64 64) u128 128),Z2843,Z2843⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4456,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z5679,Z1327,Z1327⟩,⟨(R u109 Z2315 109),(R Z7303 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4702,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5818,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7451 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3324⟩,⟨⟨Z907,(R Z5170 u78 78),Z907,Z907⟩,⟨(R u45 Z1898 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2736,Z7673,Z2736,Z2736⟩,Z3654⟩,⟨⟨Z1107,(R Z5473 u86 86),Z1107,Z1107⟩,⟨Z2060,Z7025,Z2060,Z2060⟩,Z2872,Z3868⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4498,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1359 u92 92),Z5706,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u76 Z488 76),(R Z5080 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1770,Z5856,Z1770,Z1770⟩,⟨Z2633,(R (R Z7522 u30 30) u92 92),Z2633,Z2633⟩,Z3399⟩,⟨⟨Z989,(R Z5192 u78 78),Z989,Z989⟩,⟨Z1962,(R Z6919 u16 16),Z1962,Z1962⟩,⟨Z2774,(R Z7702 u30 30),Z2774,Z2774⟩,Z3710⟩,⟨⟨(R u23 Z1161 23),(R Z5499 u86 86),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2086,(R Z7139 u30 30),Z2086,Z2086⟩,Z2942,(R (R Z4132 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4188 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1220 8),(R Z5614 u32 32),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2178 u46 46),Z7223,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z2984⟩,⟨⟨Z272,(R Z4581 u32 32),Z272,Z272⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5772 u32 32),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u113 Z2509 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5123 u78 78),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1833,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1833,Z1833⟩,⟨Z2666,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2666,Z2666⟩,Z3527⟩,⟨⟨Z1016,Z5413,Z1016,Z1016⟩,⟨Z1994,(R Z6962 u30 30),Z1994,Z1994⟩,⟨Z2819,(R Z7777 u30 30),Z2819,Z2819⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4356 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1305 u93 93),Z5651,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u8 Z356 8),Z4664,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1605,(R Z5788 u32 32),Z1605,Z1605⟩,⟨(R u49 Z2527 49),(R Z7424 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5153 u32 32) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R Z6715 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2688 49),(R Z7648 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3594⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z5451 u86 86),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R Z2048 u111 111),(R (R Z6991 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2850,(R (R Z7836 u64 64) u128 128),Z2850,Z2850⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4466,Z141,Z141⟩,⟨Z1340,Z5689,Z1340,Z1340⟩,⟨(R u109 Z2323 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3052⟩,⟨⟨(R u1 Z414 1),Z4710,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5826,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7457 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3328⟩,⟨⟨(R Z932 u86 86),(R Z5178 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1924 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2750,Z7678,Z2750,Z2750⟩,Z3670⟩,⟨⟨(R Z1116 u30 30),(R Z5481 u86 86),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u8 Z2064 8),(R (R Z7036 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2882,Z3876⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4558 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1365,(R Z5756 u32 32),Z1365,Z1365⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7340 u16 16),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z501 76),(R (R Z5089 u78 78) u86 86),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1775,Z5863,Z1775,Z1775⟩,⟨Z2646,Z7567,Z2646,Z2646⟩,Z3418⟩,⟨⟨Z993,(R Z5319 u86 86),Z993,Z993⟩,⟨Z1970,(R Z6927 u16 16),Z1970,Z1970⟩,⟨(R Z2783 u86 86),(R (R Z7726 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3716⟩,⟨⟨(R u23 Z1166 23),(R Z5503 u86 86),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2096,(R Z7173 u16 16),Z2096,Z2096⟩,Z2952,(R (R Z4150 u32 32) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27164 ok27164)
