import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1144046257687216240) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 9298167936022699835476) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 103365234393126) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 1135039055815114768) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 116011094556710) (lf 15101206735) (lf 15101206735)) (node (lf 16040943823) (lf 6494019616045590200356) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 734173610880778264) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030833321) (lf 7600833264370896437278) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564368537) (lf 765699906710355976) (lf 14564368537) (lf 14564368537)) (node (lf 2023667) (lf 103365904629808) (lf 2023667) (lf 2023667))) (node (node (lf 19059081228) (lf 954870334929666092) (lf 19059081228) (lf 19059081228)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 7010564465713276665868) (lf 1892515) (lf 1892515)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 756691601501437968) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695947) (lf 116007603994632) (lf 1695947) (lf 1695947)) (node (lf 15906726059) (lf 11409817642) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812294652502150) (lf 3441009) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879669903) (lf 8264898033328603856920) (lf 11879669903) (lf 11879669903)) (node (lf 1990867) (lf 950363986925699122) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 1062939679261130788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677893637) (lf 1080953530968047640) (lf 1677893637) (lf 1677893637)) (node (lf 16443220117) (lf 9298059819944828796958) (lf 16443220117) (lf 16443220117)) (node (lf 1728715) (lf 846773496096096264) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 7674728336952530599984) (lf 1040507) (lf 1040507))) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557105825) (lf 8855446056262632734764) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564549) (lf 855771899660582926) (lf 7852564549) (lf 7852564549)) (lf 3424531))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1144006672784883728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472298791052) (lf 950363984509779982) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484331) (lf 11946688562) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 9298023787849274884120) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 122609506680912) (lf 729111) (lf 729111)) (node (lf 1085498367919390896) (lf 8560081975002093977638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 253975) (lf 900827138461597726) (lf 253975) (lf 253975)) (node (lf 7986470963) (lf 7379472340983537303592) (lf 7986470963) (lf 7986470963)) (node (lf 778271) (lf 846754804666581004) (lf 778271) (lf 778271)) (node (lf 139104664527037) (lf 12751192120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 9371873836529263165504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 765699907515662356) (lf 7449927719) (lf 7449927719)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 954873077803057168) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 116010423418930) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574823) (lf 12751994942) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961593089371192508422) (lf 105564055535632) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 8855446045267516456984) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023647) (lf 1099005866588143720) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 104464745218086) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954929301) (lf 954870334661230632) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559213) (lf 8855364989270316662824) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 6493992581253686394892) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 15973449838) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11342749829) (lf 1080980471888609364) (lf 11342749829) (lf 11342749829)) (node (lf 15503843527) (lf 9298113886230101524552) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243881) (lf 747687708834709540) (lf 62129454243881) (lf 62129454243881)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1144052856904466556) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 9372081013107238862932) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 1098969579281874982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 6346391613663047041048) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353743) (lf 1044951123167608870) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 8707628904894762926116) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750796) (lf 774708756306296856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 1777865) (lf 103364831543304) (lf 1777865) (lf 1777865)) (node (lf 17114783975) (lf 1062946276330897456) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1080971124496269356) (lf 1302559) (lf 1302559)) (node (lf 139650863194270) (lf 8265042159511796252716) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990851) (lf 882808890453426188) (lf 1990851) (lf 1990851)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 927828389891653648) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906463941) (lf 1044951121154342920) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 882802294725836848) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 16040468647) (lf 7379472332187444281368) (lf 16040468647) (lf 16040468647)) (node (lf 64327403610133) (lf 1098994319501459506) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577312604388730732592) (lf 936852087592583204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876947) (lf 1143997876691820568) (lf 10268876947) (lf 10268876947)) (node (lf 134153036513428) (lf 9371873817837565493278) (lf 134153036513428) (lf 134153036513428)) (node (lf 1663131) (lf 97865662087176) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 130853695766576) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624206496) (lf 9372026947921477763116) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443580645) (lf 846770197963816974) (lf 16443580645) (lf 16443580645)) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 7181017131) (lf 954857684640038928) (lf 7181017131) (lf 7181017131)) (node (lf 61028331806791) (lf 950350790772703252) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823917) (lf 127554087092280) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957189) (lf 3408255) (lf 1140957189) (lf 1140957189)) (node (lf 1071953479747289230) (lf 8855337958876459368472) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 581655) (lf 134154580099188) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 855775192826708006) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 1008895937332641822) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544570589206) (lf 9297933724652820332584) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1826975) (lf 747685508469276684) (lf 1826975) (lf 1826975)) (node (lf 1139548161054572732) (lf 12752224318) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 9371900858127027437632) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 103364831641620) (lf 16040927463) (lf 16040927463)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1144024264971190288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 950357388916310052) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 1099005863165591656) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480967) (lf 116553869975568) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661736) (lf 9372026936926361485336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023575) (lf 1099009165123027054) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 103365501976618) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307817394325) (lf 1008913530189774888) (lf 119307817394325) (lf 119307817394325)) (node (lf 138551351550124) (lf 9371900844932887904296) (lf 138551351550124) (lf 138551351550124)) (node (lf 942183) (lf 8707601870102859120652) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 130854635290686) (lf 3187075) (lf 3187075))) (node (node (lf 8412490009117514285188) (lf 1144030866671910996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 9371954905720602493000) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 90170691354660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 864774695634010128) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 9372081028500401651824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 93469226237994) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 6936768500368374268044) (lf 7822131139562495524888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353737) (lf 14161330214) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 7674638258362913259556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10109185075051545919507) (lf 864774695835664408) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 133052920774802) (lf 7822284265248361283614) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007699) (lf 1098966279136378888) (lf 1007699) (lf 1007699)) (node (lf 16510779608) (lf 936852088397889584) (lf 16510779608) (lf 16510779608))) (node (node (lf 10551960982613777367054) (lf 1144021519279570988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 7822347323339725979692) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 1071960074803331084) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 1134993975837704208) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832771213) (lf 9127485448) (lf 14832771213) (lf 14832771213)) (node (lf 68727060930667) (lf 1098975076840013872) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 12819194023) (lf 8855211858086892765208) (lf 12819194023) (lf 12819194023)) (node (lf 12544308436063486623764) (lf 116011630624824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192074449) (lf 12617809956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 756694358199435294) (lf 14295408773) (lf 14295408773)) (node (lf 3825623079) (lf 9371900839435329765406) (lf 3825623079) (lf 3825623079)) (node (lf 1843421) (lf 882808890184990728) (lf 1843421) (lf 1843421)) (node (lf 68727732084845) (lf 104466221613112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 123708011454617) (lf 1080971125838446656) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 936852086116188174) (lf 15906676933) (lf 15906676933)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 1144008871808172048) (lf 15771984011) (lf 15771984011)) (node (lf 100948774286038799349235726) (lf 950363984912433172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 107764757299268) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 8265069170114444247064) (lf 1450033) (lf 1450033)) (node (lf 1827033) (lf 1827004) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 855787294433984550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1253401) (lf 1253401)) (node (lf 35737953443865) (lf 7822284270745919422504) (lf 35737953443865) (lf 35737953443865)) (node (lf 193520556818520) (lf 87970325921804) (lf 193520556818520) (lf 193520556818520)) (node (lf 2089087) (lf 13154877508) (lf 2089087) (lf 2089087))) (node (node (lf 10773096719422698307588) (lf 1080977171206242382) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6912811079) (lf 9298239982621621616704) (lf 6912811079) (lf 6912811079)) (node (lf 16577847527) (lf 846766899831537684) (lf 16577847527) (lf 16577847527)) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 1144027563506122768) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 950367284521107492) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 16375873652) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 123156241842192) (lf 9346855575561) (lf 9346855575561)) (node (lf 91882494649641645356941328) (lf 7379454321087469649950) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5973385289) (lf 846753704886501384) (lf 5973385289) (lf 5973385289)) (node (lf 2007269) (lf 936852087995236394) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711134356) (lf 1144021519011135528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8523358271) (lf 9298239969427482083368) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 765688906225369100) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 130857722298476) (lf 3285391) (lf 3285391))) (node (node (lf 11342766215) (lf 1135030262339436640) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 8855392031758801862734) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1062939682751217700) (lf 16175145191) (lf 16175145191)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1008889885857349648) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 116009215262728) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 936842191719497770) (lf 7181262891) (lf 7181262891))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 9371657641756916432920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 680003) (lf 1004417077924724784) (lf 680003) (lf 680003)) (node (lf 62129856716849) (lf 103365099323428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 954852741401444376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 9371810767442782191646) (lf 12013838485) (lf 12013838485)) (node (lf 1810635) (lf 846767998537875464) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 12617908272) (lf 2056315) (lf 2056315))) (node (node (lf 88521357582479) (lf 900827140743299136) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926222979120) (lf 8265096202707324796972) (lf 175926222979120) (lf 175926222979120)) (node (lf 7047258149) (lf 738678309348737038) (lf 7047258149) (lf 7047258149)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 954855485616750608) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906611341) (lf 950349690858405902) (lf 15906611341) (lf 15906611341)) (node (lf 13429788191944845590572) (lf 855781796473192498) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 16040583339) (lf 7600923333064909127704) (lf 16040583339) (lf 16040583339)) (node (lf 9002984002601856041108) (lf 1728568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057660081) (lf 846770199574429734) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 204823) (lf 864777994168983582) (lf 204823) (lf 204823)) (node (lf 3825524759) (lf 9298239963929923944478) (lf 3825524759) (lf 3825524759)) (node (lf 2072797) (lf 1071960074534895624) (lf 2072797) (lf 2072797)) (node (lf 1711436586065756268) (lf 130854501072952) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123158188531870) (lf 1144019869408149568) (lf 123158188531870) (lf 123158188531870)) (node (lf 55531042054213) (lf 7822347334334842257472) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 12617629710) (lf 15369543845) (lf 15369543845)) (lf 3473693))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 1008911876090232848) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858267791) (lf 1071972719723921428) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 1540256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17043571204103) (lf 107212987154448) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416605713) (lf 8265096191712208519192) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728711) (lf 14966833214) (lf 1728711) (lf 1728711)) (node (lf 1675407238955417700) (lf 1071960076548161574) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10330573011789929414664) (lf 878296496611885096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 172631513350194) (lf 9371810772940340330536) (lf 172631513350194) (lf 172631513350194)) (node (lf 1013431976714764496) (lf 1062937482385784844) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884494345342271550) (lf 13960183888) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10773348923200854310916) (lf 1008922875703066708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912794631) (lf 9298086864632337252424) (lf 6912794631) (lf 6912794631)) (node (lf 15503777959) (lf 882808890990297108) (lf 15503777959) (lf 15503777959)) (lf 3227943))) (node (node (node (lf 22541666164743) (lf 3342691) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460059277) (lf 1144030862041055248) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750363153) (lf 1098994318561935396) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 846768000416923684) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898505) (lf 138549404860432) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460905) (lf 9297915704756752678942) (lf 12953460905) (lf 12953460905)) (node (lf 5973286937) (lf 7674512142180183867400) (lf 5973286937) (lf 5973286937)) (node (lf 974963) (lf 12617859114) (lf 974963) (lf 974963))) (node (node (lf 10671579283) (lf 878307491996762156) (lf 10671579283) (lf 10671579283)) (node (lf 516127) (lf 7600923344060025405484) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 846773496364531724) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9371954909019137376334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 765703206855852070) (lf 128108608430249) (lf 128108608430249)) (lf 3277113))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 1144046255204073539) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 9371954912317672259668) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 936839992696242214) (lf 16175145161) (lf 16175145161))) (node (node (lf 40134926082057) (lf 3228009) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 1144046255204073488) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 950363986120392742) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452495) (lf 765702100364902436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44533509398537) (lf 878288798956634136) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607917) (lf 7822194193255813709854) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272265) (lf 792721504474628104) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 855780690384846896) (lf 2089207) (lf 2089207))) (node (node (lf 2326548) (lf 1008900885470511148) (lf 2326548) (lf 2326548)) (node (lf 17114341567) (lf 9371810775139363586092) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 103363488710668) (lf 1990891) (lf 1990891)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 774706000279355408) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1925323) (lf 116011094310920) (lf 1925323) (lf 1925323)) (node (lf 16846282987) (lf 801737501433020464) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502148) (lf 3457393) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040468651) (lf 8855193843688383250456) (lf 16040468651) (lf 16040468651)) (node (lf 1728659) (lf 950367285460631602) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 11006312484) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704458261) (lf 1080971123154092056) (lf 5704458261) (lf 5704458261)) (node (lf 16443023509) (lf 9371846796239801221150) (lf 16443023509) (lf 16443023509)) (node (lf 2056403) (lf 7010555456314998652936) (lf 2056403) (lf 2056403)) (node (lf 17114833147) (lf 107763951239216) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 1008911876090232867) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 9298167914032467279916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852564517) (lf 846766899428884494) (lf 7852564517) (lf 7852564517)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957384) (lf 864785690750451728) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062970471896088716) (lf 1071972719321268238) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127639725) (lf 12617777208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 9371810764144247308312) (lf 16040583311) (lf 16040583311)) (node (lf 680007) (lf 127557510332520) (lf 680007) (lf 680007)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 188423) (lf 927848736225869854) (lf 188423) (lf 188423)) (node (lf 7986372647) (lf 7822194198753371848744) (lf 7986372647) (lf 7986372647)) (node (lf 1843423) (lf 720657313635139596) (lf 1843423) (lf 1843423)) (node (lf 139104127525053) (lf 13959299128) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 352291) (lf 1080973872671359048) (lf 352291) (lf 352291)) (node (lf 14295834821) (lf 8265096213702441074752) (lf 14295834821) (lf 14295834821)) (node (lf 7986798631) (lf 792721505279934484) (lf 7986798631) (lf 7986798631)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 1008916274136809488) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 116012436684880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856897103) (lf 13154648132) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9961593097067841052678) (lf 107215269134352) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 62125695639569) (lf 9298167903037351002136) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826967) (lf 15570985064) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 846773498377797674) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122774184073) (lf 1008898681950502947) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123837) (lf 9298086847040151207976) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 738667308461096972) (lf 876645) (lf 876645)) (node (lf 1148553160883421374) (lf 16376103028) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15369314469) (lf 1135023665269669972) (lf 15369314469) (lf 15369314469)) (node (lf 13893165191) (lf 9371900862525073948744) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 765702107344224292) (lf 62129453998121) (lf 62129453998121)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 711652306021711888) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 9298240000213807661152) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 11141382182) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884133) (lf 7084261376612771282968) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 1062965521677123622) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017742) (lf 792723698129174564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605750792) (lf 878296495538143256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 417811) (lf 9371720695450234617886) (lf 417811) (lf 417811)) (node (lf 14564270233) (lf 855771899257929736) (lf 14564270233) (lf 14564270233)) (node (lf 16577896681) (lf 11811618864) (lf 16577896681) (lf 16577896681))) (node (node (lf 1288081172555022350) (lf 1135001675037114412) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 936852085981970444) (lf 1990819) (lf 1990819)) (lf 3195149))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 954849988058529808) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513093) (lf 1062965519663857672) (lf 15906513093) (lf 15906513093)) (node (lf 15772246187) (lf 936845490254381104) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3195253) (lf 5033271307) (lf 5033271307)) (node (lf 12819243151) (lf 7600833261072361553944) (lf 12819243151) (lf 12819243151)) (node (lf 64327135043605) (lf 14161428530) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1044938478649671716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 1144003925751349272) (lf 14295408787) (lf 14295408787)) (node (lf 134152365310100) (lf 8265096195010743402526) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056347) (lf 103363220275208) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 134152230699056) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910169) (lf 1080969471201902627) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115489988768) (lf 9372080991117006307372) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638241477) (lf 846773496498749454) (lf 15638241477) (lf 15638241477)) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 10994736873683535806474) (lf 1008900880973791248) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 950357387842568212) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980517101) (lf 134151156957240) (lf 16980517101) (lf 16980517101))) (node (node (lf 3020038157) (lf 3441023) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176731369614) (lf 9298059816646293913624) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 974871) (lf 1540179) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 936839987327336486) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 1008913529518686238) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9371720700947792756776) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 765699906978791436) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 936856487249707076) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 8855446067257749012544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 855771900063236116) (lf 16577798375) (lf 16577798375)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 954876376337989648) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 116009483042852) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 15570567272) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706439) (lf 116559171977232) (lf 13892706439) (lf 13892706439)) (node (lf 11216124826914660876304) (lf 9372080980121890029592) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002143725928598) (lf 15973638254) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 855777391849963562) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394313) (lf 1080971124227833896) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 846767998806310924) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 129756331606096) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1080987066810892384) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9298239987019668127816) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 103365100175396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 900803493189845008) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 116009617580070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 103365502828586) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 8264852997332330070040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670280) (lf 14161362986) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 8560081973902582349860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 12685041829) (lf 8265006123018195828766) (lf 12685041829) (lf 12685041829)) (node (lf 1007691) (lf 10738532360) (lf 1007691) (lf 1007691)) (node (lf 135256306680024) (lf 1044938479454978096) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88521357615255) (lf 900825483422728227) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926223028280) (lf 8855364991469339918380) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 12617613324) (lf 7315726437) (lf 7315726437)) (lf 3293455))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 1144001175226662928) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906513037) (lf 116011094343692) (lf 15906513037) (lf 15906513037)) (node (lf 68727060930661) (lf 11812470832) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 11476983951) (lf 9297933715856727310360) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406084) (lf 127557509644344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 8707718976887310499876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 878294296917508126) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7986421811) (lf 8855446048566051340318) (lf 7986421811) (lf 7986421811)) (node (lf 16980386013) (lf 936852085713534984) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 107764756545592) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105563922088088) (lf 1135012670153392192) (lf 105563922088088) (lf 105563922088088)) (node (lf 1630403) (lf 8855337980866691924032) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1044938477173276686) (lf 15906676901) (lf 15906676901)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 900825483422728208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 950367283447365652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 114361827065936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 89620398407696) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416605737) (lf 8855364980474223640600) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777863) (lf 1062965523287736382) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 882808892198256678) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405158271937216536) (lf 8265006128515753967656) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 193520556818512) (lf 103364831576076) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544902529118) (lf 1044949475376562256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348923201055662114) (lf 1135020368882270286) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4899528711) (lf 9372026958916594040896) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 846770198366470164) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 1008922871206674448) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412305) (lf 1044951123033391140) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 6272640672762163413028) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854093) (lf 123158389325840) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686313) (lf 7822176178857304195102) (lf 11879686313) (lf 11879686313)) (node (lf 5973385241) (lf 720654014831771656) (lf 5973385241) (lf 5973385241)) (node (lf 2007253) (lf 1044938479052324906) (lf 2007253) (lf 2007253))) (node (node (lf 972861642219094152) (lf 864785690750451747) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 9372026945722454507560) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 846770197829599244) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 15503532199) (lf 1135030259721961539) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 9371900865823608832078) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 1071946882005975076) (lf 132506789404841) (lf 132506789404841)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 1080947480969019408) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 950349690455752712) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 1044928582776586282) (lf 16040960235) (lf 16040960235))) (node (node (lf 756688309476966532) (lf 3342703) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709976289488437388) (lf 6346436649659320827928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 679955) (lf 14161412144) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 855774093315080228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 7822320294045380313118) (lf 16443138213) (lf 16443138213)) (node (lf 2056413) (lf 91268592222216) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 7674701315354766327856) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282391) (lf 927847087293972544) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691421873) (lf 8855392013067104190508) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852630117) (lf 765699907113009166) (lf 7852630117) (lf 7852630117)) (lf 3490065))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 792726454291169416) (lf 1008898681950502928) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062970472298791108) (lf 950350790370050062) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104396091627) (lf 936846589766008882) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 16040419471) (lf 7822284261949826400280) (lf 16040419471) (lf 16040419471)) (node (lf 729171) (lf 116011228954686) (lf 729171) (lf 729171)) (node (lf 132506789224625) (lf 792724797640802342) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563219) (lf 864780749256523806) (lf 2080563219) (lf 2080563219)) (node (lf 7986421799) (lf 9372026940224896368670) (lf 7986421799) (lf 7986421799)) (node (lf 794719) (lf 12617580552) (lf 794719) (lf 794719)) (node (lf 208915598835820) (lf 1540152) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1008911880453079192) (lf 1144019866924638272) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734143692805) (lf 8265069192104676802624) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892455) (lf 104463134605326) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3440987) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 1080969471201902608) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967695) (lf 14161182740) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 936853186835775550) (lf 1957999) (lf 1957999))) (node (node (lf 43431850270727) (lf 92369915805712) (lf 43431850270727) (lf 43431850270727)) (node (lf 62126769446957) (lf 8855392002071987912728) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023635) (lf 1044951125180874820) (lf 2023635) (lf 2023635)) (node (lf 1675403390463279188) (lf 12617826342) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573028832560988180) (lf 864783498371137576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 172631513350186) (lf 8855337967672552390696) (lf 172631513350186) (lf 172631513350186)) (node (lf 8302034753247350751392) (lf 1098966279404814348) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 115457101795695841518534718) (lf 1062977068025610344) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11611218085) (lf 1008922871206674499) (lf 11611218085) (lf 11611218085)) (node (lf 13893181639) (lf 9371873840927309676616) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 936852086518841364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863))) (node (node (node (lf 40133315338245) (lf 3457383) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304812884139) (lf 1080987063388209168) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843385361) (lf 14161313828) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 7674593222366639472676) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398543) (lf 138551552344080) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686377) (lf 9371702681051725103134) (lf 16174686377) (lf 16174686377)) (node (lf 15101272277) (lf 8781316786604770230280) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 8707718980185845383210) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579275) (lf 927836092177694764) (lf 10671579275) (lf 10671579275)) (node (lf 1040447) (lf 7822284272944942678060) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 7010555458514021908492) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 26940786663461) (lf 1135039058432458864) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9298239990318203011150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145189) (lf 792724804620124198) (lf 16175145189) (lf 16175145189)) (lf 3359035))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 1144046259834699888) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 9298239993616737894484) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145129) (lf 1044926383753330726) (lf 16175145129) (lf 16175145129))) (node (node (lf 79790579942186610048679940) (lf 3260777) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 1144052852273938448) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 950367284655325222) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 846770199440212004) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035244958226898321416) (lf 756694357796782104) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 132504104607913) (lf 8264916051025648255006) (lf 132504104607913) (lf 132504104607913)) (node (lf 1843417) (lf 801728703729385480) (lf 1843417) (lf 1843417)) (node (lf 2023655) (lf 936845484885475376) (lf 2023655) (lf 2023655))) (node (node (lf 2326540) (lf 1008913530458210348) (lf 2326540) (lf 2326540)) (node (lf 140200686117023) (lf 7600959372857044434988) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 855760899175546892) (lf 1925315) (lf 1925315)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 864777994168942608) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893197963) (lf 950363984107126792) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 96767761121328) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 9371702677753190219800) (lf 12819243175) (lf 12819243175)) (node (lf 1744981) (lf 1044951123972915250) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992432) (lf 855787294299766820) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704425477) (lf 1134996726496591896) (lf 5704425477) (lf 5704425477)) (node (lf 103366039732372) (lf 7822347315643144585246) (lf 103366039732372) (lf 103366039732372)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667)) (node (lf 16980599027) (lf 127555160834096) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843104910) (lf 1008911880586788928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304816) (lf 9371954890327439704108) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 846767998940528654) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915941000) (lf 900814488306286608) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472298741900) (lf 14161133582) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726061) (lf 104464342564920) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 7600959361861928157208) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 679959) (lf 129756533588076) (lf 679959) (lf 679959)) (node (lf 1085497268139327664) (lf 846774597621006374) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893331) (lf 954852741804097566) (lf 10268893331) (lf 10268893331)) (node (lf 4228177943) (lf 8264916056523206393896) (lf 4228177943) (lf 4228177943)) (node (lf 1827023) (lf 846758103201513484) (lf 1827023) (lf 1827023)) (node (lf 1139548161054703836) (lf 936853188714823742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 801728704534691860) (lf 6912794663) (lf 6912794663)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 1080973869248479248) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 1826976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1071971071261786192) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480971) (lf 109964249595920) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446929) (lf 9371954879332323426328) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023623) (lf 1071986467847127148) (lf 2023623) (lf 2023623)) (node (lf 2007283) (lf 7010555475006696325162) (lf 2007283) (lf 2007283))) (node (node (lf 88520954929289) (lf 1008898686447255592) (lf 88520954929289) (lf 88520954929289)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 827459) (lf 846766899294666764) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 114361960628286) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185285) (lf 1135023667417153620) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 792723705108496420) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 756688302966505488) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 9372026976508780085344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 792727003643379754) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739076749) (lf 7379409281792660979736) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 1071972720931880998) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 846773497975144484) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605734408) (lf 864774695634100248) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 942131) (lf 7379562407478526738462) (lf 942131) (lf 942131)) (node (lf 1777817) (lf 936836692550746120) (lf 1777817) (lf 1777817)) (node (lf 135256306680024) (lf 855787295105073200) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1288081174635470870) (lf 1135014320024813612) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 35738356228145) (lf 9298059827641410191404) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 1044938477039058956) (lf 1597603) (lf 1597603)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 1008893184392282128) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027366541) (lf 1071972718918615048) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234301610) (lf 1044931881311469616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3228021) (lf 2885804043) (lf 2885804043)) (node (lf 16040583345) (lf 7822194189957278826520) (lf 16040583345) (lf 16040583345)) (node (lf 12544308436063486623812) (lf 14161510456) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192107217) (lf 1062952877159186468) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876933) (lf 1143997876692082712) (lf 10268876933) (lf 10268876933)) (node (lf 134153036398740) (lf 8855392005370522796062) (lf 134153036398740) (lf 134153036398740)) (node (lf 9224371956932425629850) (lf 9127264264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144052860663513322) (lf 12617924658) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 123705863954585) (lf 1080969474624847936) (lf 123705863954585) (lf 123705863954585)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 855761998687174670) (lf 15638241445) (lf 15638241445)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1080958476085461008) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556295) (lf 116008409301012) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 1310776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731336846) (lf 9371846792941266337816) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 103367511432038938879508502) (lf 1728700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 1044926379994841126) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 1080953531370700830) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 7379562412976084877352) (lf 4362543129) (lf 4362543129)) (node (lf 1585320401457315920) (lf 792721504743063564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9335178535360133824700) (lf 1044942878306795588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 1008919577168183374) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1044923084413141012) (lf 15638257863) (lf 15638257863)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511147) (lf 1008919572671741968) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843434569) (lf 116011094540324) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 15839002732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892837519) (lf 116553870237712) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333661712) (lf 6346436652957855711262) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777753) (lf 16376291444) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1062942977796014122) (lf 2072821) (lf 2072821))) (node (node (lf 720660063086346376) (lf 1144006672784883747) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 9298167911833444024360) (lf 532543) (lf 532543)) (node (lf 876611) (lf 7010510422517748121612) (lf 876611) (lf 876611)) (node (lf 3227907) (lf 129757942218856) (lf 3227907) (lf 3227907))) (node (node (lf 6912548903) (lf 1080987068958376032) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874309) (lf 9372026963314640552008) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960348811304) (lf 855774099891798052) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 927825091356721168) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 950337595827666952) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 855777398426681386) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001325701) (lf 3162479) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707655931444491223180) (lf 8855148807692109463576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 116011094638640) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8707655926492527198244) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 12685041813) (lf 8855301933377975222302) (lf 12685041813) (lf 12685041813)) (node (lf 1558312547588390986) (lf 846766899026231304) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 16510681304) (lf 1062952877964492848) (lf 16510681304) (lf 16510681304))) (node (node (lf 88521357615247) (lf 900825489529700416) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028272) (lf 9298086849239174463532) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852597349) (lf 8707718963693170966540) (lf 7852597349) (lf 7852597349)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 774711497837576208) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611397) (lf 14161117196) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930605) (lf 97867272749106) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 16040419495) (lf 9371720692151699734552) (lf 16040419495) (lf 16040419495)) (node (lf 8117540287063797563540) (lf 130856044576824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 104464611000356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 4228325415) (lf 9298167906335885885470) (lf 4228325415) (lf 4228325415)) (node (lf 1810645) (lf 1044938476770623496) (lf 1810645) (lf 1810645)) (node (lf 208915598884980) (lf 114361826410552) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 123156108132504) (lf 1135014321366990912) (lf 123156108132504) (lf 123156108132504)) (node (lf 1663171) (lf 9298059838636526469184) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1062952875682791438) (lf 16443547845) (lf 16443547845)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 927847081589604368) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 1044951121959649300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 127555966599272) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 107212584452112) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 9298086838244058185752) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023641) (lf 1071972722542493758) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 936852087726800934) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 48932092846089) (lf 1144021518340046878) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228276267) (lf 8855301938875533361192) (lf 4228276267) (lf 4228276267)) (node (lf 123709890896033) (lf 855771899526365196) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902398014) (lf 1062963873886077008) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1144027568137027662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 9372081002112122585152) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 96766955749396) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 22541129293831) (lf 3228003) (lf 22541129293831) (lf 22541129293831)) (node (lf 95119232770189) (lf 1080980466318344208) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1062965521542905892) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 6494001601647080685604) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898509) (lf 131952334995472) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460909) (lf 8264898036627138740254) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 846754804398145544) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 1062952877561839658) (lf 16980549845) (lf 16980549845))) (node (node (lf 972865490711134344) (lf 864785697394393132) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523358271) (lf 9372080988917983051816) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 7010528436916257636364) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 15503515783) (lf 1135030264486920288) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 8855446074954330406990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 1098968479770247204) (lf 15638257865) (lf 15638257865)) (lf 3178809)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 1134990677302771728) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 950350789967396872) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 1062942981286101034) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879669927) (lf 7084306412609045069848) (lf 11879669927) (lf 11879669927)) (node (lf 1745107) (lf 116010422566962) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 936838887815708708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677893651) (lf 1008895936929988632) (lf 1677893651) (lf 1677893651)) (node (lf 12684927125) (lf 8265042151815214858270) (lf 12684927125) (lf 12684927125)) (node (lf 1810587) (lf 846770197561163784) (lf 1810587) (lf 1810587)) (node (lf 8389615723) (lf 8707718983484380266544) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282383) (lf 927848738507571264) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 9298113870836938735660) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693637) (lf 792721504877281294) (lf 7315693637) (lf 7315693637)) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 1080956277062172688) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 990906280788394124) (lf 950357387439915022) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177963) (lf 1044932980823097394) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 8265006119719660945432) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 116011631607876) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 846773498109362214) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 188435) (lf 864777994370547742) (lf 188435) (lf 188435)) (node (lf 4228276263) (lf 9372080983420424912926) (lf 4228276263) (lf 4228276263)) (node (lf 778319) (lf 104462731952136) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 1062953972912341048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 123158188531864) (lf 1144021520621748288) (lf 123158188531864) (lf 123158188531864)) (node (lf 11953940559313576148996) (lf 8855365002464456196160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 738678309751390228) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 79187223900077411688054791) (lf 3490139) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 24741897609229) (lf 1135012667535654928) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 116009483894820) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574827) (lf 1062953976402378814) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43432789811215) (lf 94568939094032) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695672337) (lf 9298113859841822457880) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728663) (lf 14161576004) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 7674701309857208188966) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560988168) (lf 878307491728326696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 172631513251882) (lf 9298059825442386935848) (lf 172631513251882) (lf 172631513251882)) (node (lf 1013431976714764448) (lf 10738565132) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678942) (lf 15570796648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 12617678868) (lf 1908841) (lf 1908841)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3506535) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 1135030259721961488) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 950357389050527782) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 8560036937906308562980) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175837705) (lf 139648916504592) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174817457) (lf 7084324430306089467934) (lf 16174817457) (lf 16174817457)) (node (lf 14564368585) (lf 738678308946083848) (lf 14564368585) (lf 14564368585)) (node (lf 1040503) (lf 104465013653546) (lf 1040503) (lf 1040503))) (node (node (lf 86871821664394) (lf 927848737165393964) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341855) (lf 8265006130714777223212) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 8707655913298387664908) (lf 1990887) (lf 1990887)) (lf 3424519)) (node (node (lf 31338833174565) (lf 1135039060579942512) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 9372081009808703979598) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 801732003874881574) (lf 15638241481) (lf 15638241481)) (lf 3391803))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 1144052854756982908) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 9372026969911710318676) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1062940782262845478) (lf 15638012073) (lf 15638012073))) (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 6198817661073102192664) (lf 130304812916909) (lf 130304812916909)) (node (lf 132505178595529) (lf 950373881725190182) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 7010528450110397169700) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389073414974177288) (lf 878294296514854936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080969475564863656) (lf 8855211861385427648542) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272217) (lf 87970057486344) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 1044931877552980016) (lf 17114783987) (lf 17114783987))) (node (node (lf 19059081228) (lf 1080958479508570156) (lf 19059081228) (lf 19059081228)) (node (lf 17114325151) (lf 7822320301741961707564) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 1062926485121597452) (lf 1925283) (lf 1925283)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 900806791724777488) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906513099) (lf 950367282642059272) (lf 15906513099) (lf 15906513099)) (node (lf 16040943787) (lf 103365905481776) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 11879637135) (lf 7084324427007554584600) (lf 11879637135) (lf 11879637135)) (node (lf 64327403610181) (lf 1071972721737187378) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488242360368) (lf 882808892064038948) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981044251920580612) (lf 1135014318682636312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134153036513444) (lf 9298086841542593069086) (lf 134153036513444) (lf 134153036513444)) (node (lf 2056395) (lf 846774595607740424) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 129754184122416) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 1008911876090257472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624304800) (lf 9298239971626505338924) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 7231871352502177021966) (lf 15906709733) (lf 15906709733)) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 927836086473162768) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 950349691261059092) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 114359947362360) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957195) (lf 3383707) (lf 1140957195) (lf 1140957195)) (node (lf 1071961176731369638) (lf 8265042148516679974936) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 974919) (lf 130856045215854) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 103365233541158) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544570687510) (lf 8855211866882985787432) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703804) (lf 1071961177536184382) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 9298113881832055013440) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118569510) (lf 87970862792724) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1135017065582231568) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 950350791846445092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 13959954512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892706443) (lf 113262784528400) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 9298239960631389061144) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1630359) (lf 15839420524) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 8707655929791062081578) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954912905) (lf 1008898681950724136) (lf 88520954912905) (lf 88520954912905)) (node (lf 16980091053) (lf 8855392010868080934952) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 7010501415318493364236) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 129755123646526) (lf 3162371) (lf 3162371))) (node (node (lf 15369347237) (lf 1144030864524427348) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040680) (lf 801730904363253796) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 774702701744422928) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 9372081019704308629600) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 801734202898137130) (lf 7315742795) (lf 7315742795))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130304812884109) (lf 7600770210677578252312) (lf 130304812884109) (lf 130304812884109)) (node (lf 16175079633) (lf 1098994318696153126) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 7010555471708161441828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 864780748853870616) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 7600923336363444011038) (lf 16308920467) (lf 16308920467)) (node (lf 680011) (lf 1044923083607834632) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 882808892869345328) (lf 16510779624) (lf 16510779624))) (node (node (lf 1288081174635470862) (lf 1144008874291871788) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1441187619047669808) (lf 9371846803936382615596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1062952875548573708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 1080950779503951888) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611409) (lf 1098994316682887176) (lf 15906611409) (lf 15906611409)) (node (lf 1941613) (lf 1062946279820984368) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 16040468623) (lf 8264916047727113371672) (lf 16040468623) (lf 16040468623)) (node (lf 12544182333624451366932) (lf 116011227922488) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192107185) (lf 1071960076413943844) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295441557) (lf 1144021517937393688) (lf 14295441557) (lf 14295441557)) (node (lf 4228325427) (lf 9298113863140357341214) (lf 4228325427) (lf 4228325427)) (node (lf 15101305045) (lf 855787292420718600) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 114361155321906) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1080969471201927232) (lf 123708011454623) (lf 123708011454623)) (node (lf 614467) (lf 7822320312737077985344) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 882808890587643918) (lf 16443613413) (lf 16443613413)) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 1135001672419213328) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 116011094409236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 104466222415934) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176328683662) (lf 7822347312344609701912) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777875) (lf 1540191) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 11140530214) (lf 16846315699) (lf 16846315699))) (node (node (lf 711652314142883974) (lf 1080971123556745246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825541145) (lf 7600923341861002149928) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457315920) (lf 801728703997820940) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139544861982818492) (lf 1071964476071067716) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 1008919579315667022) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 9371954901322555981888) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 10738630676) (lf 15638257831) (lf 15638257831)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 1135020364117164048) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523123217) (lf 950363985986175012) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735787) (lf 15973220462) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394254614662) (lf 116561319460880) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11216124835161333628944) (lf 7084306415907579953182) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6510288981) (lf 720652915320127496) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 882808892466692138) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969714099905612644488) (lf 1144006672785104936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592287) (lf 9371954888128416448552) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 6494019602851450667020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 130857453863016) (lf 3252619) (lf 3252619))) (node (node (lf 10847144904496058220550) (lf 1135030259721961507) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 9372081006510169096264) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960214593576) (lf 1044925284241702948) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 954846689523597328) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 950340894362599432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255266859) (lf 882798996190953514) (lf 8255266859) (lf 8255266859))) (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486540) (lf 9297870665461944008728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 950373882396278832) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 96768029491236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 927848735823216664) (lf 12013756563) (lf 12013756563)) (node (lf 16443220147) (lf 9298023791147809767454) (lf 16443220147) (lf 16443220147)) (node (lf 1810643) (lf 90169080578056) (lf 1810643) (lf 1810643)) (node (lf 16376463576) (lf 1071960077219250224) (lf 16376463576) (lf 16376463576))) (node (node (lf 105014166282395) (lf 900825483422752832) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441187619047669808) (lf 9371873825534146887724) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3408145))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 864783491727163408) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906414733) (lf 950340894765252622) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 103366039699506) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 12819193999) (lf 7379562404179991855128) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834406036) (lf 134154579509304) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 114360215797796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 878296495940796446) (lf 2080579607) (lf 2080579607)) (node (lf 7986470969) (lf 9371954882630858309662) (lf 7986470969) (lf 7986470969)) (node (lf 16980353237) (lf 1062952875280138248) (lf 16980353237) (lf 16980353237)) (node (lf 208915598884972) (lf 127555966140472) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1008911880453079192) (lf 1144019866924613667) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 9371846814931498893376) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1071960074937548814) (lf 16443547813) (lf 16443547813)) (lf 3440925))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 954868679756480528) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 1062965520469164052) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 129754989854828) (lf 16980484269) (lf 16980484269))) (node (node (lf 17043571204107) (lf 89620801110032) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695672361) (lf 9371873814539030609944) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777815) (lf 14161526846) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 1044938478783889446) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330428896601853558792) (lf 774711505823563816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8254808107) (lf 9298023796645367906344) (lf 8254808107) (lf 8254808107)) (node (lf 123709622460577) (lf 882793497290637324) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 1071971073140834384) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348921001831055364) (lf 1008922871206674467) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302181895) (lf 8855365006862502707272) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 9932570644) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 40133315338247) (lf 40133315338247)) (node (lf 130303739125925) (lf 1135023662652096528) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 1071972720797663268) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 747687701855387684) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 26939175854089) (lf 131954482479120) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686381) (lf 8855193846986918133790) (lf 16174686381) (lf 16174686381)) (node (lf 6510288921) (lf 720657313366704136) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 1071960076816597034) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711117960) (lf 864785690951942188) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956063) (lf 7379562415175108132908) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 8707628891700623392780) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 1035920284480454790) (lf 1144037461594194016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135164195684672269221896) (lf 9298167932724164952142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257833) (lf 11007164452) (lf 15638257833) (lf 15638257833)) (lf 3227961)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 1143997876691730448) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094792527882) (lf 950357387037261832) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 1098971778305130538) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 3408241) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819243179) (lf 7822176175558769311768) (lf 12819243179) (lf 12819243179)) (node (lf 1728707) (lf 116011094655026) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 1044925280483213348) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704425491) (lf 1008913529116033048) (lf 5704425491) (lf 5704425491)) (node (lf 16443220133) (lf 8855337962174994251806) (lf 16443220133) (lf 16443220133)) (node (lf 2056415) (lf 792708304966385672) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 104465416306736) (lf 1024123) (lf 1024123))) (node (node (lf 105014031999119) (lf 954868685058244672) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691323553) (lf 9371900847131911159852) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 103364831592462) (lf 7315693605) (lf 7315693605)) (lf 3391763))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 1134999473395925008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062963874826322060) (lf 116011094360078) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132507057873069) (lf 1098976176351641650) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 8855301930079440338968) (lf 16040583335) (lf 16040583335)) (node (lf 974937) (lf 116012436914256) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 7674638259462424887334) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080563207) (lf 878307491057238046) (lf 2080563207) (lf 2080563207)) (node (lf 4228276247) (lf 7084324435803647606824) (lf 4228276247) (lf 4228276247)) (node (lf 1040479) (lf 114358336749576) (lf 1040479) (lf 1040479)) (node (lf 139105067180221) (lf 1071961172301299768) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9298086860234290741312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 747685509006147604) (lf 7047274535) (lf 7047274535)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 1144019866924613648) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 122606553661476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 1098982773421408318) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961376916589078724614) (lf 107213926793232) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416572945) (lf 9371900836136794882072) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827015) (lf 1071984268823871592) (lf 1827015) (lf 1827015)) (node (lf 1675407238955302996) (lf 8781505954281794551846) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 10330573028832560971784) (lf 954855490918711336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1414197357364789290) (lf 9371846801737359360040) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1013431976446263456) (lf 6272631652368769122316) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443547838) (lf 15839232108) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125905692598437) (lf 1080980469741125716) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 8855392028460266979400) (lf 13490512007) (lf 13490512007)) (node (lf 62129454243913) (lf 104463537258516) (lf 62129454243913) (lf 62129454243913)) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 1144037459110920208) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 116009617260582) (lf 14027448521) (lf 14027448521)) (node (lf 17114718443) (lf 91270471270436) (lf 17114718443) (lf 17114718443))) (node (node (lf 44531361882121) (lf 139651063988240) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 7379472335485979164702) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777877) (lf 747685508200841224) (lf 1777877) (lf 1777877)) (node (lf 974951) (lf 846774598292095024) (lf 974951) (lf 974951))) (node (node (lf 19059081228) (lf 954857689941966892) (lf 19059081228) (lf 19059081228)) (node (lf 8523341855) (lf 8855301941074556616748) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 96766418878476) (lf 1892547) (lf 1892547)) (lf 3178761)) (node (node (lf 22542605918217) (lf 1144046255204073507) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8855446078252865290324) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 91270202982438) (lf 15638241449) (lf 15638241449)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p34910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ae46387bf1ef542a62868170a0c314fc83050a7918e218a852c6f70e2941862a88863118e1efc4629060a10b14fc8425049a11e412454d90638da6415e24b9056a09f150c84550498e4214fc36986ed0de62d245a19063167e413c8248b44a0c71bcc5a184970dda2d24378850d0e424164369895706e2418c811906915da22ec46084bf028e231c43687fb108e0d642588309023605cc192804303d1419e279849720cd428e7be90a18726427e435886d1021427628486030e29426e431907d918e2312422c6030d89210e24b854320fa06c451a8a9b09e604dc2588843108a22fc45a87c10f561edc0c5909902b1413e2a1904ea13303c40c050978e36425629f86fd06ea1d52849c53f0dfa0dfc3aa5091893a1cd445e88c1117e21b443287bb0aa213d45a0818302361f5282cd059211f1bcc5a1508d89ee1542845c4ff0a5e1572844c755210f23144638809072542168119069117a12fc45f88650aa1420e37e837520d142062a1905aa0ff22fc45e50778a820dbc0c6506b90ca3df282cc6d320d6416483b8b45209f41f42828497209e12c42788f91168141f62828123153606c483dc5310ab941e642188bf104941de36986ed169241d638f90738e6a41c67cb8f7ca0df046c0918a9b20a714348295059892e1b4c2a18b4509de416482a506d916a211282cc54915da138c268906b20b22d2c08d8123153605c41ce837d19b141ae59f905916960dd4835506386ee418a7cdc4971f3541ae36986fd20d2417a7cdc4ef09623e6c7be50698a7e1c6c8118755117a22fc46450678962056c832c843117e1eaa831c6d320be14fc38d9023117a22fc3e088c920c306342658754a0b3416482fc6ed1691417642188bf0f81416e2829034a0b3125c369872f0e3e0da419086e50de2412c54d905789e6048c82ac4b1209f211445a87b70305412e381895712b2143438a9045209e2d148258aed20a706ac828c14702e1413e2a381b10abe15740b6840b0a361824826c5c90eb9412e2a0904989de411e39a85511f2f3e5c45e50458e06151c2f8858f0e5619bc3ae50438a821bcc5a18f7d2086218a81fc541207d410e46387bf1efd410637086e90b1d40fe4088f7f207b21b43e35031a07a40c4576503d8a1a15240a38171023604bc5a19035168a40ee7be90399f32060a81bc8bf0f6940d6299855ca0632cfc815834d153640b4818903382364082818c50d02e240be2748710a05b1bb41b4502b86e6194c1c990298f7e409e4638808a04b151c381875ea0471c6c39a50218ca6407e0c1901d8f7e406e46387b2a0331c0c80bc6f3202b13fc388501382f6068a0eac03d03a91f5629a83c30969176604487d5116e1dfa2ebc5d90bae13aa037c1c90bb201ba808c38b06d109e60e580b704f2094a807c621016e09f41294fd185ce3f443e640bf817e14b2806c50d0e061c4a3f1c6152015074e02c81bf0fc607bc2b0856703a6401480547e3837e1f543eb88b711721f2c3f181d30ac6402a7d5c4d309aa3eaa805c0ad0495402629784b6a00f1424303871287830eb41e050058a321f2a40fc861103d400e7e787caa00309bc1294fff875a12ac1df48b18b5218223bbc6ab0c1101be03781f68e2f1ddc458470f8e1e135438b4fc39f861f82441c8b311053ff630d86588f1722e43c54ffb8a721d227fcc7e50ede3ed23b3c76700113fde07982e69feb1f5445b8ff38fd60b9a3b5c76b00113fc62d986589fdf16f47f6c6970bcd22b645688b3111d3fae7e582ee9fd30eb42d084ab07813f9e3d188b30f193f9627e84b69fc710d4214852c9fc305743bdc77b0f611d3e29384408e8f1d1c28d874e80d701ac2754fdf80de13aa7eec5c90c111b761d683c10dba3f6e40e88af913222ba7eccfd111193f5e3638771903a1dc445786da8ed318440e187689fab1f8445b88169fa71e2c7e8c8b90fd91da6054863711161da43f0824a91271ddc4494fcf916e1f523ecc88b0c6d1dbe3b787d890f315bc3bb887888bb0ecc035845d0ba60f9230fc61d0c3e14b27e6c2e91f971f5445b87ea9f9321fc2f34fc78fae3f1645c87e29f8722dc3fa47898a321e227e0c3b100a216e41e54fbf89fe12e228cc8b70fc1111602981f6887f111428c843e8f1f21843c7481b9166206a7dec1c700a216e40f44fbb911e1f3e45987ce8c57167c01c81d8818318ac060825290eb1dbc43a856e9f7318dc7dbc7e1116e222a7dac1c300b207ba7d9c7951f63231c3df4faf899a1f0c45a884e9f5b015c2df81ee9f57150c2ab875d0a4e117a414c8a510513ea62a185050ab93e9e2a18481084211827c9c5451f2539ce0e081bf038639ca7d2c0b704de034a7d1c6250d153e867c181a9082f05ec0134411882e134c20846258c4a188c2964f9f8a1605ca7cec50b02e93e6e43285ef917e210a2f6c5ef0ac217b27ccc7b51f2f22fc4324425884a119a41ec7050e021c9c2c747798ef220f27cac54507b6108423f84609f270f6c2324f918a86122c29885589f1f108421d4f8d8f7e231c3d44f8b8a1a05d27c4c75502ef1f1c43688ce82db05dc26b816c9f0f02fc1294f858b7a18543364f83829605e40d44f818c8219442c746538a823dfa321c6430ca6163a7bfc3731ef53df629d84ef0aa13dee0a0818c9ef314ec23e8f7789ee15327bac0b5017214b27b9c1bf03a9) (ReplayFast.packedGroup 6 0x22828b7c11b22db13fc87d516b86e640c28b4c34b05c20e5a8b3c1c7064d459638a85cd09d5458e3818710a2c30b8c0854f7b8a82455c7bd8b8306d640928afcf9516f1453e193914f06511dce00488610ee545761a58396a063150481844b78dea12da8adc5a70b1d456686c8862a2af15041bf8f7aa2ab125c08d84b0a2a721948a8c8bf0f6a06128a7c04d03d1453608d914b818a06028a4d0370f2d3f9645a8fe4908f21b4423479d902a1e72554c84301422aa46924837918e20da8a3c2e105be2932554c07d01022aa20afc03f01a5055e0af84c102ad450e2a39142a28b43c440650fb893a43ea259c49d09651f5624e87d4a28719e43b048a3914a228a817c4d7205d450629c864b0e8944fe38285f10e1944f609c90f4a27714e43a24fe5901a0e620adc15b02ba046c091808316f62ddc24e85370dea3f9287dc6eb21f54436279910c896f127429b84b6a27314e43a5513785be0e6289ac4871f2544ce24e84b6a2630dbc09b8393205241da897d07f101544b6390837d1f1314fc7c450898a7e4222895c1310256009a894c4210a5943f629d871b21f9449e3dd886d11813e267c4818ca227151c8895125a0520e5a891d0270729448645f87fca23f19fc88d511d879e212e463884b0999446e38387090b1d446684f8396a22f150c24885030ab1204e40a8812a22b233441dc8a51075444e391875ea22301fc0ae510f8dea14dc3a4510d8246056a5a0c54106fe2d02885c42108bd44261b183aaa1fb1d5484d8550a1670db41c944b7825e12da2a6c4f508ee153280dc5cf0c112d2e03f8d3e968b3dd40134b3f8e4a1d22576c531146b123c2ac4843a1662d2c29f8843167e28d45a281af15da0dfc7bd87c710da233c39090928c7717ec31d858e953704e40ac4a35946a2a6c8598b4b0a7e43f4576908d146a2a6c09b90b3169614fc80d510587f213240ac484390862d14845c5430a0a41ea421ca351536210c576813721662d2c837c53f211a406e43188c70f7e0dfc0c64b4380fe0562421cb3f1086152487e8b450a0a422c3888b4320de060c3da88bf1192406a87ecb3f146a2a6c8598b4b0a7e423443188c7118a406c43288bf0f6a210c38884ff168641bc0c150eb87020e9a80dd0b3169614fc37b872106f61d5231dc63b0e4e1d125a3c183203623125a0c71b21d63dea51ad0fd15da210c8598b4b06fe1c3c59f853f1ef61efc4638863220a06c45a28a35220e2d043018b4708fa154a883c4f508f2153a882d0b3169614fc87e8aed10861434388837f1ef61efc46387b309d2440e0b891018236060a87ecb3f21662d2c0d5837b0702398287dc537096d43b646388c5212925664048811118e21b43df886b12b20632804c49d201140c6846813710de06343e4c8150f912cfe59f903115360d3487d5031a1fa2d148188b3f21662d2c0d690ed15d943fe1a690e4a1fb42cc5a58b3f06ea14fc51a8721212a231446388090f66218c1ca81850202154a87dd0b31696439459f5031a0620da472c5031967e3934818834d153540c68188e58a1f314ac3a450f7916a1fca87ac4f7211a056c879c86721e322d43d650ef8e0a1c042c750ed8e42194c875c177212543a645f88bd0e6d439e38d9086a1cb1c8484350e3899a1ea4463884aa10f0dd48439094a04f409c462439190120e42870c4791ccd431629f90c4a1bf151c1c281a30a561d7a853d0a70f7d3e3627b853b1f1a063286ec72b0e52163a86dc4a10e521b427dfc49d1f7d436646387bf0ca5435e24e8535096d435624e84b689670f0c25950d386da0e52868c53b1012218c45d83950aa61a7c39b50cf8b4e1962866c4190885432e0628184a193127425950c790da21aa859c8430e0642cc38850c589ee42842a850c38b56163a860c13902b542ce28684ff0a0a2a6c5a19059168942c60c190aba06e1eaa847c137203e06327c6cf8d02b541667be8865117e1ed4824504b826e41da824c123030541162a383870cf21d8a051c14d07be13aa050c0a10016028a821c5330e912d262fd904492af1efc463880907291dde2e485a70eed210e5a48aed2156210c59f8a3505ca255c5a39043091e2d124acc4c10aa1255e5a48aed21560b4484786c910862cfc8248b4b12ae25641728b470cf2412a5a4d0491696423c3918b490a46416454d850d21661b4c0d68b45146a14ec85888bd118222fc43688650f76154c7be818308f22d0c08d87d5168142ae4218b3f0a820dbc86090ab101143064218395167d423e8248b4b0e06151c847875ca17f177438a508fa0922d2c4ab89590cfe1a1485d505f8cfe1a142c75059a11e13cc24b86d320b2048c2585059a0b22d24423886d118242f282cd0491696417c5a285050e06151c82c895712b21c8c299874b0eba186c82085c90e29417e27b853b0aa2219445f88bd20be42f636990b4a1771b94378858ea17319e43ae50b18e321cd2848c7030a8e1b8437487232161412e36185a92089210e8248b4b21661c0c2a386d310862bb40d7838503562d143af8a9b0a761c6439184f721722d2485b90911685210e84790491696150485986d310862d1427790550236048c54d86ed0dca1bc45a4871f209542e636984ed0a1a13fc54d8b43216f048c82ac49720a942d638f8734a167416472c50b18eba42be33786730b1d42b629d8f7d10c6)) (q (ReplayFast.packedGroup 6 0x22862848f908923150c28484910abd15465bd884316fa154455381230f7f14ec1a7913c8aa32dec3d68b7d09de14ec284855110c6231c3df88a12172046c462870322be45f436984ab0e2606e45bf8843028e05cc5218307080e102c23e82e31e4145f65be853b02b62e045bd84ef0aa222f643288bf117a42d28afc50902e204d40a38afd1486062c06e80d522bd23165be84ef0a76154443188c7118a45ee8c88b82a17340ec5be4aa98a7640e42a848a196fa056c5c08b7b0f5a180c277853b0a12154443288bf117a25d44bc870f1a461b4c85c47b589d21c523d6cb7b10862ddc3da850d0a0a2a9c5be8123010614ec3d647b596f61ed445087e116fe210c521830705c62aa2885c8250f56056426483f908f6290a450cb7b0f6a056c5c087e11142210c5bb8a4301022dfc1718307035a2bf42a18b4117061c0c38a8711193634942d4816522f922865bd907b0f69209e4508826a11b211c460507b8a8641ea576c6d30e1d1f862a18aec8f5b423443388b50f5a0d3c0ab47b596fa2ddc278815b1702210c3f08b7f0bc61ff423b886510ce22fc45a87b5117a209c38f81830e6a12ac1fd8081148543ee1e7818309560fd2872c5ad0c1142e68118b828fc32df429d8b7709e2125c0ad8b8112e61a342a8886310ca231c45f87fb10ae1ed445e83690e3e14540c187350e6e061408d86d30dae183c055863711160ca445b83090fc2092c1ae504789e20fe41e684c7079e1d4c5bc865b0906442a7c6c53b208d348e38187110e2a1b945a449898da61c42435c53b21191ff629d8550869322fc45e873482b7210c0ad898906921ff427f85050a12348a3e3c541026e06321a4c9890f8e1c8c1a4815b108640941b5886b09da13fc284834b0a763e34170838f213e15427c6cab1173646ac5c5486b8e4640941b5853b06963e341c7880b102222fc43687b510d6060c08d90fb211a3df45564f8d86961c8c812836b05c22ac41c38b07026e3e3408d812321f62e6a4c4c50d0ffb1f1c39190250a8e1c0c3ae82ad02b6210c3fe898905c23c624c4c3490f8e261c4c48723146b151c381875d0cfe1a1482087108f8f056c42190b90f8e13b427f85050a1228d469147c79086056c1a5815b2172210c1a490e517522ad417087c706da0e3a3e3c80d116a1eb4528807d23521f1c0ab50b982b6210c1a5815b069242e4421917b17522e94170918121b22c2a8bdd0e502b542e6286815b10860d2c85c51258e4e1c942c750b982b60d2442187f317520b841cc880b102222fc43687b510d6060c7be87c782361f1a816c51d0a561d321a4c15b10860d2426884d509da143427f85050a12348c51a872321713dfe45a88269a472e245cc8aaf01060d448d44a35946a0d446918ab4946b1fcc8d64349a3360d223fed02d0e210d268c783488f8f43ec5cf434982b6210c1a4834b0ffa1f1c0ad88431efe469429985491469446645f811b0f6a060a7bfc37106962e24557808323522e6487d811b02ae1eb445a880d07251ff63f98b8f156a46b404190fb0236469a3f9c37123610d260ad88430696210c0ad911906921f1e8bd8ba48693210c0ad9119236645ec1b8853f160a0d247bf82d122490d2658283710e4214fc1c486fd1efe05043e087c30f8e22fc45a886d0ffa1fcc467835b06921d6c12381eb0cb60b1a8d9c15b108644641b8872123022e2452582df01020e3c404880b101a231c45f88b50ff61ed43ef835906121bb48c685dd044a060c0e7811b065544661a5836d236613d46918a510a760b7c88c9106a3672e3c8d8c7211a4612fc84451afa2ee0e3a3d8c7b107ee205441647bd902a1ef28d6cab5171e2e7c8d5c0832353048c8d3d0b102ad445e2999116a34b14cc8bf4a45810629128d1c723220946163919184a33f231c29f88c50ea946662a19034a30b151c33c9184a20b151c85c4d238a761c842a890ed10c5056e8828b7d0a0a3e448cc910516fa150c282853302b61c8c381875d0dda1d1438685a71fb9056e4218b771a462e0c55384f9069e04e40ad91950f5146668828b7d0a0a45ea882cd23154e210c29d84f723322dfc8cf84ff0a122dec5bb8123010611dc2f18f7710ce22d441387ad2209467e691919f17061c0c8d0c6ed0e21467e553919d8a76465c8465199a3322e0c8cdc7230a8e1c0c85c51998e422a9c27b853b06f60d3c37e813902b61ea43d688c7116a2314433875b1eee196c2348a43220e192c5bb86030d79348e69191898e0645c6376905b8a1a1c4264bcc971d7e01bc2754d23a3122dfc2868843170646645be8a43060e0b8c7c88b770102178c5c1918115fa0df42a1905b14861434299855908d20e24691915702ce1efc87d88c716f613c48b851998a7e46245bf8a4308fa154c8cbc863232b231c46291918e4214fc1bd9190a3271c841be9061a0c2130425f8f88a3231bf43aa518f8c064636376870ea317192c3a351898a1a25d44bc91878dda44fc388870f0e0214e431d50cd8c5e433225bc501096d46161c38760a307152428e8387034512be24b84aea30315242998507035a15727f2cfe50f5945fe2a181b30ab9419e0919066a1b30dcc86c517d89d61734304517b8a66150c51a50d9a1b20e428bcc18322ef40dc4055175913a1a9a8b9c3cf07f145c6411879507f2042c1e683cf01aa3e9c5bc48a1916a) (ReplayFast.packedGroup 6 0x20c629f81390dfa20c44678752a45b11a4521847908e62ddc5bc83db084219ec22f5115889e44543a9522b826e03740ac90f1240d48a627481a2a44b1814387521b879e037490d9206a38b4714258521b9efe0fe28f7c50909ce13a420991ef0e25402e37590c8878f402c0de848f078d442e29384428aab011404e43c7a436402c0de85570aaa25d44bc910b16f61bac864842b078e1d1489287052455442e55381bd23a6402c2458b7709022de41e7853d09f2290c03f849722161bdc09c9210a21706f455391d32016122c5bb8a4300fe155c8858b7e831703740c5521ba44a2ddc0de900b09022de41e78aa709f2290c03f8b810aae15545bf846924522dec379922b21921bdc38183b717060fdc38d8665243548ae3798710a45348945bb81bd201612045bc83cf0a7a2a9c8e98b8109f2290c03f855716fe125c9148b830e36199488586f70ea6232c09c8832a21713e438887150da6177488584b0a45306f4553922516ee13e48058557244f1c0c4c490b6a44b402c24581bca44720ec3e25221a24a14b28aac6d322a9487e38d87529f073e0c013521d89ca1c5290dc753243341f44115217808e034a90ac5130ea5484e7d89156899b133441483f8a423438c0ac520f8c1a164c2f4920d8c6e213c440500ba01606f2885c5ef2215482e020809ca41300fc21e507987f641e425652078f86062a902c4c907ed480e00a809ca4030edc21f51ffa27e47f68928748a3f71bdc38190fd170547be36991eea3f30f3c22851f790aa22028bdc38722f547d61c381a8a3e716bc38951f18b5e19628f7c3b7095947b629991eb8a0a15628f4c67b08c5479e09184ae8e7f1cfc29651e58ffa478e4318fb11029426e84d87fca3c312bc8efc5ef10ca1ff28eec66523ae2e0a3bcc44f0d461de445351db8296009a8eac71b0ea943d65be91d521e947662948466a1eb43d455351d7870e40928dfc5090c0e46fc20951d5954e474e091914716f547461bc818ca39f17743894a9b89ee2a6a8e6c65b2397108422f455f8a0a157a8e4c14b0231471e3b98856a38b41940ac51c38fe20b9a8e0c7230eb946fe27287129ef73dec8ab8723170546f6303870ea3771c4c1db85dd07e9451e29a9146a3571bdc389514789fe046c883c6f321a91fd63b387f4953746dc43390f1153543d681c91b6a11f109c296500b8a0a40062988558917f13fc45f4fad8236435a7d0c34f2355326629a84ff0de6432264bc06509d525661e390c8918f1bcc25948bf8a5e156245cc62f0e6d22de37e8752916b1b4c459c62f0e6522ae64c8c968c7717c431d418b8a7a062a452c50d1a45226e29d90f49133150484748958a76256236ec5a10db911160e48444911b15247d0488984c21da243ec2d3228d21ee29d910683ab16940ea40a38a92028a43bc1cb200121ce0e0900a90e316741e0486d841a3eb2315c1bf0c55063e2a0818e83df07040f7424b8386092a1dec3ad07790efe1d683be83b306fc0ec44518a7a1142258c497096112b624b84ac8aa714ec2a947558a7e1d5240ac541031506462a081908eaf14fc3ab47538a7e1d4a3adc53f0eb5115629e8454889f14f422744538a7a114a0ebc1bf03ad07460df81d0900b2054402485190da2142418c86d10611e6e436879a8f7721b43dd482b90da20aa3b6c8b30ed91e8e45987a28f0722cc3c147f791661fda42ac8b910a91dae45c876a90c322e44554819917220623e6c8b90f99213e45c888c8b8f22942e34799914a1e62419c8b51065044645a811080bb22d402e47df916a1f7a426c8bf10991dd645f8774900f231c42747fb918e1fea3bec8070ef9217e403889a90bb201c4444821900e20823d0c8610f411e4e43087928f0b21843c247f991321fe23d2c8990f4915be45b856e883f22dc20f4767916e1d9a42dc8b711291e4645b87908b8f21ec2e3485990fa171a2b7c8710add215e43b856e90ab21cc2b7451590be1452429c85b0a29214642e8514909f215c28a484d90b21452266c851099920d642a84cc9067213c266483190a61332417c84d0999107e417841e8f4320cc20f479f9062107a3bec835083d04463d081108eeb1e7c088405d8efa0172004c77500111db63b680088a9b14ec2a651b9828206362a0818ca36f13dc2a7c53b0a9d12ce27e8535096546d60a381a28eb314fc3ac504d8a8e4132809c549202540d62a390349fd300ec7f447e383861f8a212c54508490f2e1d883ca8da312843684f8783963e1a08cc4a3023107a60e381e883ef07240fb455d8a8615722adc5430ab515662a18558896b127425a44b9893a12e2230c54508c1157e2a1855e87cb0ecc1f242538396094a231c54508c5117e2a2845e88cb151423244678a8a119a3b2c5470ec91d762a3875c8ec3151c3b04311839a0c420d3c549034d06862a481a0834715240d141a58a9206923afc5470ebd1d8e2a387628f5b140c3d650258e46409286dc70721b5403e0e5900e8183072c0604f838a923e0a8d9c7110e1e44fc380863aa3631cac3948673169242ec38741a98a9206a28d6c3dd09d546ae09c8f7789ee14ec0ae90f31eed46a62108440a34b00fc04d504d8e1241328bec55122bf13fc379812f21ad44f689087c0a17301cc1db840e9f231c443818f2196822e0a462c62f087d1eb62a185310916156a2a8c7ad0aa2))) (q (q (ReplayFast.packedGroup 6 0x4642949cf7d10c641f4947905923222ad2948c5dd05a21aa2947c3852049444e8898aaf251b49fc582528ba03e48c2889cf7d10ca17bc8898a89126a24dc09187bf0962210c369870f0bfe17dc1b191251ff5444e7be886320b23ec48ab91130e062ad2944c0ed08cd4a0e3f4824a97034a0c08390c316062e64524847d155a21ac432907f10c641f45ce897f13022e044219191216a2e7c3698703070a1d8c3af870f0e561ca42e4923ca1874a0c08390b7155e2acc5448f7d10ca41fc81b886320fa14ec4858909092e1c7c8c890b5030a1cdc4038ab50da6031431784190e060e143b1875f0a361cac394870f08861724861528788b6124a8fbd1f70bd542de7909059149604e40918183216e1edc36990f120da44340ac84af069e01cc03f83b7108646fc5c44ff18c423fc2941d283155a2e64942c37920614a0e93f9257155d4a067cc886aa4ff048c1bc8898a4fb122433d86c2a447488c22a527b8a0a1f828c5c3630dda462a93cd21310c5469603191a4a4ef1adc3875275876a14b2939c6fd06f643f2938c6790ec549be92a87fca4db19dc22f526b82ee1d62934c13724cf1bf489646e98e461c0c812875d073a458c38a874b0dd21b842e49246a4cb17fc387526387061a243b152618b92437292fc5f721b949763af876322c61c54395872924b717242d4858ea4b3056403f8b8ca3a33ec48e852579efa49561bc88631f6246e2889d157156a444c300c36b237117e62fc86010b1d494e2d792478c36163a7d0c6070e293e4617c83a49ef707a42e7800b03ed3c8e1088f0a9e433c8455684f717313c8627984ef155d375641087d2970329245568b9916ff01f47d0483f9e4612ac6ea46838d0619f42c745518eba1d7c32d836b107e11521e3c3e509d5041e2a883c7020e2de6283907a96ef05048964afd91761cca41fc83f0f92063a521c3b7088525e61f180eb1f4d154608383c70a0e1f845bf81070aa214cc1e385070ab206b457e8a43114212045bb8b7901ba0f3c0838533078e141c2ac8469248e115441f87c91ef515461e38107035a2bf45c08f2112f21bcc2a84979820e0f1c283916292eb050440a45519f222e041e381070aa206b457e89751e4120161ac8805118525d61e381070a0e25d44bc87030e2a17dc2ff90dd0eba19fc85d4f91878e2e0408381ad15fa141c7c852519f321ff2927d0c70ff949360a4809ea49702cc069524988d2139420a51fb87b6117a8f7cf8123d344943a24107878e041c0978107078e140437990d6a3bf431c2a9517d8122052491d517b89d205c2828c5290881411e302918c9f9316d41e54b7d81ba063a5bdc50d1313181438a410793122df45bd81069f1f477c2584e67879616c42204b7b96f63df443285ef16f6046c27784b10da648942a84b8383521f6607280e9004d041e8f78b7716fa041c23c8a42820f041c4c487d916f925de241842123d11f665bd83c70a1a290c82884ef0a9e218c7d881411cce120c0c58b78820f26248f78b7716fa2dec2778f7d10ce3dfc52184790fb2041a4b9d10b0e991f661e3850d0fb225cc1db85390c9625dc5bc83cf07f201cc04088430c0a1ed63da923a92ef120c7c7497387f64634040860510851f662ee918c820f041c5c047538ade1f621f4c60f100d041e5be91ef16ee2624521847916f63df44338f7f10ca17bc431907d09de0f1c286917d03f218140dc8147247601cc048809507762e0c08391fa87771c0c38a41078a9211e47be88671efe218c83e868d0a761c6c823871b07720eec1e381470a1a11e47be886f0f3a218c83e886509de125c29d897712ea25cc4bc83e922f6223406a8107018e0d2436987130dee212c3a98143027a16f43b38fc8a3f70f1c28684ad07ee1b4c1e684c7079e1c4c5bc87030906108422f8b830cb6487a8bed17d078d2bb6853854e931326245768b7d23de2ddc5bf854d10ca40dc88091faa48f196c3328b8324831c8c919c7030eb947ee5bf854d10c63ec41e3850d1ef641468288afc93132dfc5be91ef16ee1534432903715da0f1c286898915fa051c881498996fa47bc5bb8b7f15da2e045bd854d10c621942f784ef078e14347d891fb2466046c4c484b0a4670f1c286923302e12bb65bd91ef16ee2df42778b7f08ee153c432911915d9477622a80f70d4d2bb61e38551248206e4048809502ca2bb45be91ef16ee2dfc23b8b7b09de153c431907d12ea25e49248b7d23de2ddc5bf847716f613bc2a7886320fa20dc4ba897916f20f3c8ee845501aa491a576c55116fa47bc5bb8b7f08ee2dec277854f10c641f41e3897512f249040398165012a02440dc8aed16f249260769247a2f62232922c6fd23a9490e3be800895db2df45bf8b8123de2ddc23b8b7b09de153c4338f7f10ca41fc1e783f90bba2bb485a48b78cca22da920c3c7247648fe0a381b8a47b17fc2c7523b8a1a05ca8fdc70323f60dfc5c1523989d205d291bc14702e947be5be8b7b23de154291ac1e1004d47be1e3809909de181c3fe88650bde47bc08d84b1095e1b4c1db91bea4670f1c0a38afd24630de48dc522d8cca11542648814a3df47bc7cf51d38d0a19fc8204aa780c608f21e3c3c721162a9a335c87f10b619aa87ac4e508cd2a9e5be8aa7245a43d2553caa714862df45bf847d236e219481b8aa723a6060a917c37d0f8d) (ReplayFast.packedGroup 6 0x19d633a86710b1d4e8e11a81e8a7430afc121539f8c5a163a7e5c0591f9521b60e0886ca73b400c0eb539b8396094c2c28026a5fb012497e53998b5a4e5602481e898cb4e546325397a00a4cca9cac38b26794e4e1908710a7230c7c389538f8b5a08dc9c6c04303d14de61189378a7171e143e8532584b24c929b0c2390d760c1a0fac24f049a07d49b081f6a713093401353878baa07da9c2c40b013d07d62bf81f5004d4e0e2e781f6a703018c02f82c899b333441b08cd90a8e15249bfc36d26fb0dec1bc8b1899b30d8466c537b8f9e18aa444c59d11114de62e7937780c607da9bac61104954dce30686369f0b112c7c253718082027a9b7cb0305d94db60788055010921460bb875a8c2f185c30c88510e712dde37e8b76a6d7400c9a753698bee4d9e0f9823ca6cb13d45d7536389ea4b829b0c01b0b1d336666c85470a920e229afc05726954d7628c861126314d6e056824aa6b303dc17353578816124a9aac61504954d4e34b93518b7a17a29a7c05926954d3602c81eea69717040f753498c2a4cd29a3c6450b1d4d1602c85bf03dd4d0e38a87110be242ea9a0c4ef0a9d4cfe8a98552a67b150c2a481b8a6771e0c3f7533983de17a499bc85d0fb94cd60569323a6460b9a999c03503a14cc6802824aa65f141c2ae532d8a1a1c52995c257265300bc7b94fbb9f7618da992c0a926494c9e01a8f72a64b185417593239606092a990c05926413f4e1758fd301994c862df8fcb85d63f2c0f7531f8ac2159c31b531d81124c6e4108786a63302a412553178e3e0de48dc87c1206e448483f818506b6098439c419f833e06641d4500b89fe14dc80552218a72488298ac4070b5601141e553138b4e47ca089c4f508d6153a05dc1130176009a988c4b3156d428685087fca61f35e474682691e2917fe2ff8712a61b004400f80d2a61716c42da8746a6133c6475882631b254bbe9778eb0a60f3aa412e8d8aa60b0cb4981c11506214bae98192eb1ae6097c6b252eb84c24baa981cd8f1d5a097477a53018016005c09952ff82ce026a97ec5b303d14bee17f83a4a5f30d5477c52f78f3a21ba97ac1ab03454bce2778aeca5e312042ac52ef9b26097477c52ed83624662975c2691d094ba67ba9216a5cf0d547104f879f0e14b2972c7610ec61c2486e52e38da612ca970d2790ff9113e287844ea5bf1f1441d87c30a8203741e788330a1e114296ec3cf10654b6e289844ea4d70dfc9359156a5b307cc2ed52d7a07a455a96ac7d509251196232846309ce14a40d447d589fa1f5220bc5a7047d053696681a7034a053420b511ba2361d8a969d0dd223f1d7c88f87609eef11e47bb52d190ba1f4a967d191166143f637e90fca59b05e40a581a2a59737541de51c982f24722964c5e901124b1e3c28886a58b149c3b051db829a476a961c8c923214b06960855d09aa135c86f52c18a3a146c1c29229257f0e143af4a718a7e14f453852bd8702069a88ec53d2239133629e83cf09994aee09c9066a5731c7c39b50b9879a42e295bd22303214ad632d92b387061d8a428c85111814ab695692b525663b8a95ac25704c635ca959c25d1af14ab674692ad1d094ac612b82651de94abe12f8f14a55b09646b24f7780fe3dda915c07f24551026465919087ff10241ff84ea8b9b17342e584ea958f13bc27984f1158d4a5e2d49296a33f467c2a7508da11a408a955d0c70a9d3f1617f829a9e43465445d4b039f8a1fb2424c47d0aa51ba608386e910922e6c93d8b9b20ba2c0c8c58f2117354aa644986369f6f18442cd86371f6e092a790cb9d17323c848619273173d430e3819044a16f1464125505d831206d2424c6e9216e212493d8ab09093041c85b86e924f62122526d0b102b121262798123035e29345838137109248bc3e190f102b201fc4508b8a909329340d78b07109241745d3484990921b4c282916316822ea285bc6e9020e430c85b918b1561467e8cf8862a54f17c438752a58f76200a835d03720d54a8e29c864b0875291603e8a44a543048c44d529f8e1e17c42fd9125228146c60768f94a1331424301840c97031c0c3af91b10ec524265a4870e8dd3041c5c08909155a42640d78b03026e25fc4c086e924ce2e7a84cc1af16062e7484c8b41173d4a7685a929ba0fe1f0284cc1af21322c0a8e8c00d0139426692c8b9c9213041c4848b80909304dc2798123238a12c442088491f621ef484c8814921306bc8e8929b1512242455a9157207a233c1bf86fd0eb219945558533090247aa484d1d12536242c48486e8a537417494ac123168d444e091837f113141760d7905d126a24dc58586e98a661ba282ed29b026e13cc09185052226409494a836b0da6063482e84b0a53714cc46e88df14a21ba628286e8a3a306bc8e88a8915662d0455a92598a0a48c48b187c106931c7c3698348a3a306bc8e884f3092e141492c8b090e3614c4450855915fe12045808665079e20c292cc4f302464a6c09b8b4122ae1f0c45090f124b14a6e5a08a4ea3a3048c0d7922703062c2c09c91d10f65489e28284f3244d444e29888a10ab22e3c240807f24562e5a5c0c1071702444c5cc8f210ffa218c83e929b23222e7a94dc6ed25294a6602480d2a52f169c3a35295a04a0e74949c7231ff5444e0838b811e42444c9498aaf02464a3c5d28b47968e)) (q (ReplayFast.packedGroup 6 0x448c84b54dd86e605044ab54db902642ca5bdc70316f553660918898a9af1c0c93154d58c321df2941c5fd0bea43723bec77d2505521e41b8fb1290d132606e8fb1106e2df41b587630cb61322a69c86520fe524a4acc6ef09fe25628a1c3832285534627784ac83eb07240fa51dd88ea47729e6c1412799185e3088616a5bf11bc96f507989e241e28e2c4f323892f5e23e847917ad516ea2d843ca99f1c0ca0050f5a1ea1d8aa66c6c308561afaa65c4c70eb5532633890ba8c5b108c31648bd917a1ff2a63c6eb096552a63038412a43b134c90e4f8982823e22a41c5531efa52a225ec75f06d603742399483098212f495b53f1a7e221baa62c08122e516d698a8045079616d438954c388e6154c5be88628d0f1a1c23354c187c24f926b2c2671ac952fe3828714a97b0f2c21f54bba47a0912a5cc5f50e2952de8798158a96352c478c54b5876a0ec422154b38e361cdaa58c2651d614b6e3ac84c725b552be03991bea9033e54157847ea8131084a04547da90251f45d9548188ee52020aec07d02b941be09b906e9f131bf47c450d789fe435aa56d1df119d46ae36991aa82bb0d3c0ae4b7d9f622df2a55c137032152a62388a6aa4eb127c93a54a788fa153aa52c7cf264d5286a508a5308fa2ecaa51c443087e108424954a188f211dc52d53fb839a4feaa4fca5d096e295a866c3b7219952760498f9ea937108423154998cae1d32a4bc71f0ffa3e5e7cb87368f4b1e9440e54958946128418854938e3e524631a8736a91f0b6416f8842a25302647cf44b58a8a44a21e4c3c909694fa621093e8a45b0374916548d88e22852a45c3bd29132064440548781ba13260c584c908a95216344847ea3f702041fc447f884211fc8fd54838ebe0dac576818e902b03745768814a8fb11dca3e548188e22eb25a2c4dd02922d120bbc177032148e626a9238a8ff048c25851c786ce507a1ebc3d7238d51f62358bbca8f7097c7095479879e144441a5477a2f20e4aa3ac2db072951ce1348e2ea8e322541ca546f8b720f2a42fc85f0fb9493e9278810a8db45647be546b8dea4022a34c6d32011519e102935ea8cb443409190b0a8c703547ca54618e464502a2fc51b0ebd01a603481f6a8bb011c099545b8b621962a2cc51b22094a069408184a8af15ec32c513da27a0d6aa2ac39522ef45dc0c24e679cce10f2a29c18322ee0e52a28c095025a05b2a27c30906b13f9e7f380cc9fa709647e953f190260e529f7c2e5072921f643e93f127de28f2a26c2d90729512e85a80c528815126065818487330b6c1cc473b8c6a1cea4abc9570319511e38f93f50e69511617280dd215d156e240855a958b141c2ad4a13942611d423d8ac49427284c2368a14a8872b24569846f1435115e22b84eaa883449c0c2543f85c20e625fac6790d122fd2a1ec2df16d550ee94d9230a01313ec804440f8a060f6c242840ea873079c1495437901a0e5aa1ac2f3020d1a0e341875ca867095c75854318da60ca22ecc86d00ae1762a17c247052150b61b7837d179d201640290b4a857175c0fb53cb8b1216141da93caa85308cca0b54278d5a1d72a12c07f1a25508e0508d1290a720cc4295421838607141af541f83b60cb2982d305064d50763108252a837076c1484fc583b63f12a0cc6c90e59505e2db82812729505609b818a89a31344296541385ea0e8aa08c62f052d503e3e19156a81b1b4c1848328a8170e0c7a4540987c6119aa03c7230e954f863178fc4890f035424393e0a80b0f742ed47078e0e49c2a01c303074918fe31f858e954f4edc0ed8aa7013950061c19270a7d3121c9f453ff87060e929fec2f507494fee0e38324a7f30b841728a3ea7ef04dc89653f5a25e0e529f9c2e105ca28329f8c87d05b2210a9f7c2e105b6210a9f6c36f215d090611d929104814fae1d9849f09d545ee26a917a811f017c01f809e811b0234000808ea7d319ec8fd53e7865a0c943658310a7cb039c21253e392a2254c01353e18cf63e4a990c20726414cae12c9318a5ff010497f52fb86c24bea957c2112655126e12b92ae8223126c088477589361dd23d0c3af0f41107e1d7841e8f3f0ebc3cf477d875e1df29edc54727b54f7e1b193d6a34b08b48d252f18a624bc297ac14725e907562829162837f06fc0ea4871806e21c29d8c4fb27614bb628392eca58306bc96053dd86120d74123829706260a5296dc66525b61d5a830c71b06ee4182857c957031d21a62a6847710d2228c35447098362413a383c7090e0e43748578760898b3ec42a0871f20ee131440343fd80ca0ff41f253db893e0ecc286870309d54f661c19024a7af1bb43a353d589ee13cc4ee52aba5562302399d07f0e654f4e27d852f21914f461b083aaa79f1c0c99653cd8cca0dfc95b53cb8e5a14b29e4c23303d14c1e9838ef0a78f004c01080d2a78b0df45be53c388d24a8e1d883b525454f061d883b50a72192c221526d876a0ecc936509987620ecc84c53bfa2a64d029dec235229d4eee11a9398a773051c85452f3a5e606329dbc1db05fe09129dac50d22c521de05b8876a767076c193482788da45cc41386a8a76314bc25a523d8bee48f2311c5c90c46163a9d7c505275b1c0c92e53ab90c63ec44ba53a98132181c12250a78aa6429c0c75279a4f2154a9d3c36b21f94e965ac837f15dd) (q (ReplayFast.packedGroup 6 0x549479e51cb8c2223ac054933083234b7c0c8487d90fa041c8e58b5505ba28da8e5c2d505ae296a8e2c149192d4246100936a9d1b3a346f24e8184c23a02756c57128ad3a36706825d1a991006200806507c92d160e481cb059129e60a28b44905303cc8a888c88f5f0f3c29e84f9092e048c8e281590da61ea43d7884b10521bdc8e7917294ef13fc1e5449b94ee4ac424d8ee294ef3a34756825b1d0929d627f85370b9529ce79d8eb103fa3b6a535c6b3248929860bd81a094af003c1884a39842a082473c4a2b879e11bc06e92b6942f4cb42d493b488bb143438181470a9206b499785170a361474275923308ba0682475c59f04d24c9a3c6c5332121156e298855a87b70d3c79d40bb81760f6c52b878d05ea4f4205dc8eb14f202ec53983db14ae06bc0d88a2b24d2285a477c18506b60314a1748eb87b6295c3c68361017629cc9608a2b06f20f6ca058a568f1b292405d8a730a0a41ec47588ef07b6295c05d8a7311da29dc0d781b11456285c3c6836b06fa4ebc53c48ed8a0a14cc1b188e9a7be1bb43e3d5390b951e3638f87c70f8240dc890907f030a0d6c130873681771e3405d8a7907b60e0c52b478d87b6295c05d8a792a960f6c52b80bb14f2409453b8a6114ea1c7c29d88e911da285c435886310ca40dc83f81850306524c39b8033023a29241b092fb199628e440380ab019a1e343e7876d0c56014c03c8eb11a76010c04d4a61817629e41ed94cf14ad02ee8c888cf218e1bf41bd872107b6295c47788eb232621ac5158a17070206ac0a392f5034e02ec07684ed0a1629ac8cf846b14c140fea7f81a6946b06bc84044658e3e0d621edc3db14ea55542328a73146a1ff427a918f14c128d651a919714f10f6e51a8a79232e119451a8a7906ea1bf453985530a9a520c2348a6107b6472c7ca865b01da1d6451588cf207a194a51ad55508ca29cc812836b284e28acaa39031142d193632692149023493c1ca446588ca28ac4088b7714f120464088a770e4623bc4758505146920462328a2b207e2042aadd0b502360c24aacc6d30655555e0ed923d0479424684891eca307460c99755538e36550aa74c1ad0a0e554ca744465a84e29e42328a77230243fc50b5427a3ae5552848c7230e06509c8488744aaab119453b524596921ca4919446586da119453c924511a2204c40855538176068a232c46510162042232c46520fe554685a954f8da60752408c46506da42cca88834b142e28e44088a7916ee491451588c92493051c0d69037220242a2408c8ef11d61c0c0ea86e5265a48f4395867f246511961b6871f11de23ac539954d142e1194859839506960b4451c881114c213d43fe886310ca1fec83e903720fe464439b8a790c5e229453a9493030a29241ad80c503b6091c14a48118a1a0b4447788eb0c0e026412281db14920b6c53a88a514f2491484188cf0da6431c80392490aa5119647788eb101220447d8907d218e48c48c887fd145629e42768d2308ca29d2aa6c4f7249e5442232c553290611a4232554ba1be28ac9da954714ee552638f86d328761cd2402c71f1009551e9da88ef11d6474e38191d32381114e22988628b971d2438787110b964492aa2c14901263e72aa1c34d210d409e8139190aa833d7c758825f1df154fe3b987e6aa7b0abc0d4553b8c8e163aa9cc6f10b4e1c3aa9bc1bd034554d617487ef0ede4d3a7fccff910e554ce3818762a73f127c25085210a464e7a36fc5a10dbd54c69418764a6b718449ad4fdb87de0ef236fc4ab1ffe3f6c36f477189561dc47ff552daa5a184412f87cb0a320d5412580ad1b4154be2bd86088e2f1c5c36d406d80de07dc03684eaa6d74dac0eb552d84be18aaa95c25f2a4954a606980b50341549e00a800d013d54962cf81d90f9614643088872aa471a4c9b955218d224dcaa8fd51f007200f46ec551f9ba200ec753551d821e049a9c5c03127160222a8dc00d049a07a2a8cc59903ad545e0fe81d6aa2b1f743f481ef000a092aa89ce591cc20e6c7194465870e1a240768464aa230d3485950c1869a4302a87c5030ab1444627c9110a84701fca11550d82f20682a85c1b1265d49360b8924d02d94b9e73092e71c811e9609387a507811b7625586c70db954260ff82111d85541e69d83f11ea13dc634b869d1ee1478e8f18552a7574eac2a95505838e072411d538ba71606faa81c68b059553be81b88650aa54bde97b8108a9db53b4a774e359c8a38441aa8e34aa032304863934087af0f541eb50df8356051c38190dea9ff143405dc17502e2017c02080ba8e870e041d4473f8e861cfaa7ec14703564af2a7dc055005603c404454f98b2616fc1f9869b0bd153de2cb94e710d94c3e23985529acb4c3c6b251338a0244caa7ac1b10dd118a6314825297af11cc5eb54f388d24bca229c83720fa114aa34d03720fe51a2a78c7b3117651a60c190b5023651a274fc0a701993a2e7458e9f040e39daa77cde51bd208746f7530fa9de4c3c1318d8ea9df09a41328d789acb3ab46b2930ea9db53b4109820f1c9153b671682171c4953ae2eb83c6a7af0bdc33a86bea42b0d9c9eb51dfa3be229a226c4c3089a2132229c45508a6131c90a548788e6521c4318552a9d3051c0d681a6a9cf1f5c40c83bca9cb00ac2c994e387e20ef2a70d4a1176211ec5e554df86ea) (ReplayFast.packedGroup 6 0x5404e917b265900ee0b183f107ce3964680826104b6095418f803b1c6234446ad82330086562201dc4ab1cb20c4c01d816307e20f9c2ce8d0104c217ac62e85e51a9d317602486df1a0a08cc04f80a1029242a236fc4ab007616742f245eb895600ec2ce8d0104b6388c2f2cfd70781058e72c8d0104b638840b18de5063e0c7471886df1b85058e2f58e591a0218440e1825502c6317c024941703d20c74189857118ba4ddc2f28cf31c7e0cc47254cf38b3a0eb436f8dc51b8e1b1c2df820b23ed31760b18e590bd6317c189831d282e33cc6838c5d1a2133ce0b18e590bd6317c18e941719e61dc42f24cf38bd6058c62f94171cb20c4c1528cf31cbe38fc1978e4a99e7058c72c831d0626317471a4c5f9a0239640b18261063a0c7c6a186df1ab5317636f8cf71b8a1b1c6a545e59b7e1b7c70441639c4217ac68082611a8e33cc6f08c5f18ba16741548df30bca0ef40148031007633f46de8063234a027c0b1850b285517962de868f103e1792679ce2119e61dc467e4cf399e638846808de904c2351c01f85bf04aa082c6e08fb524963662679c5bf1c4234041308d470b3a0954014924b1b3256141058de28bd7167468082611c4209540fc85eb005200c46cd8cff0b7e33cc6a3924b1bc63662679cd9b19fe16fc0fc859d04c208cc6f18cf29b3707e42ce826104b6379468182291b3637ec2df8de3aafa3ed22f5ce591a02096c71085eb0ad216fc6f18de51bf608a418f8e251a06352c7184de38bd616fc2b48e591c4233fc6f182271bfe0c7c6a58e089bc738842f585bf0b7a378a2f5c59d291607e42ce85ea9bc737841548df299ff378c67f822719f9378e11682331bc137062ce94e69b3b00fc9254d9b84aa37946a68d9d0086492a679c25519fa33bc679804924951dc61f8803129ed1b7e01d859d1b821b7c3b8881f0c6a15a42f2c8870bc9352e2ce803104420ef440e881f115e221c36c86350bd934067098d011c2e16746a583e71c42366c6f14dc180763ffa6cdce1f063a00ec6e04d019c42378c12a8fbd1c22383468082291b3637e2706ce111c42378c02882551f7a07e46a583e70c5e383c6fc8227045638bc7068e1b2ada1a7470985ed063a221c6e08785005a054cac34e0f9c42378c6cdc3311c1e0c4c7094d4b9c42378ca378d4b044e37e47088d9b1c2e539402885b92b02435c1e5558186360cc47074d9ba8de38846f18d4b046a386c1138df90b7e366c2c981f91a020fc42f5888110324ada70fc31d063e370470f958b1ffd352e7108de30c5e09547de8e170b3a352c70d85ad273207a4abb804d063e370470f958b1fd1352e7108de31a96539618e8e129a97366c6808e211bc609547de8e1707e200c42ce946f0c5e3704ac095771a9653947de8e172b170c7c70f84ab2b1556067de8e170b3a505c70f84ab1ffe562c709546f9c42378c709831d28dd55ceab992b780624adaa37ce211bc618bc717956d0092384c18f8e1f0b36366c6808dc1005a560470b946f094a0c4c7078e11021e1b1c0a981270e2f1c5c3d355819c42378c709831f1c3e166c25595812b173f5c1898e0eab0338846f18e13063e3fa470f4d9b9c42378c317825500864e3c70d85932b0238bc706956d0d3a384cac581f9045237e42df85e710fe3f3c9a68d9aab17095418f8e1f1f7a385c189831d1c1e37042558fd71fd156067108de304aa4e3c70d8593008618bc9e482330b6e16e470f8e172b1255dc6a58313063a5602ac4d52701a54ce610085bf00b24ce2958c5bf00b24ac280dc22f2035561e04580551b37492c6cd4e2184be3882ac2cde904be3842abbd5771aa5398e2558e62a8f751ec72b55838b7e4ac2ac0cdc11c1e12ac7eb8870a793010c9e4557f9c2609746f5557da66e17aaabdc77f2af33f3c43655779cae09847095575aaea352c12b8d46aaeb098c12c8de2aae752242f6557187ce0272ab7c8830fc938be717826704c23832717ce1d04b238baab6cd4d1ab2096c6a5556b85be4572ab4c0dd01960b6408491510f2d0e4e1c9880d21e24302ab3c7d9111955967de84b8a67f032c99f55638f82063a6eacdd5037d5586091836f1131557e8ed84ea8323050437e837f032155761e7846f08a9114e2299340aaab1a4c34e8cdeaa97076c19552c5a202551a0abc4f90de6551c864811b076e055a87ad2c521e9551e37990d6a8270d84a0955258a62120421e54ff82460602a74c6070829538e38190068f634c0490541578f62055a86ad12b21a9520e0c1945f8f6640dc83e88650eaa12fc3fe54578c864852a1bc16d22f6102c9964095812a05ca899c6f3226550be188832aa5ef4bdc2a95183828e06b48c1525d8706143492e5427a1e250da341c5090e06458c38a86f10dca4a0c34149738a72195c4b944158a121052a05c14729d14cc6275840302e94bd6381945f1f514ade2cb94e290e73f3c28c8fb50ace21ca26fc4df09a6139c26c85cd0472100c30452b183de4cdc2f352ad870e03b43b285270a56119c27381a89f3b02647ce5291828a04a48545269a55a0a44083510fa7b626f2775ca8906c6443c3918eea9f0f03043108f86a49f0d8c37a88bf27a63cf621587469dd72c2c49b89352322233c863886b11da2c12764c4b309253a6e1b193df0e1e0eac3179290872f0dd481383969b5b3a6c6d68eeb1d92))))) (q (q (q (ReplayFast.packedGroup 6 0xb943bdd1232321122684081af020e06b41a684890ef6210c0508a451a591dee80583b10dd6041c28291ed0a66406491292f10ff2263c4c388dd174e25ea244d081035e041c1a687af1e1642048f681af020e0d3409c8b85149226044bf8b8705ca13e48888b9b0f521dec3c6848920fa2e7c5c8853f0dfa51e484a4b85827242040d78107069a51923d7c139210206bc083834d0f5e519405d47af85a242040d78107069a47b423485050fc24bc48eb87af17162e3c5d38b848f5f04e403f8d0306ea2e7c3d78b968ff3402c37589590ff210ac2fb91e88ff3402c375895908561c3441e874488a3055c5d187f908a12e3627d87e08ff34bb45c644518ff22e8c0ab81071bc606cc0a0837308a20b944ab4451820e0dcc0a085070a66156423487e125e222845c58b930ca60f3c06e8a2b0f8a1f2432d883b11a212dc2288b9b0a2613c484a92df17521bdc8e04de382ae2e8c3fc81b323122ddc5284baba28a44423fccba302ae2eac3fc81b30a0e378c3f08b069bc706cc2838de325e22c026f1ca2308f6288c08382e5036646248c68b0b06da17746fe866522e91fe60ab92ed0ff12eae4508afe974f0b941ba8dfd07212e8e8408156973b0e241b68e6092ef03b44bb4b8d8366493c6f14b0983fa3c1a559c1231685293e3908df8931b091c1ae489b8de612e20abc89b1566055c5d184f7149e04e4435886510ce17bc8788c5f108626345ce812323ce51fc5a18159076e1b4ca578b8c931b226c55981571746293c435886721e204e427f86f3131a2e347d68b42931b226c5598157174621ac3798a4f10ce43c462f91bd1085262e89592d49137262c584889b020e055c5d18e0d1efa218c83e919121be2eaa44dce0d02ae2e8c7be889b232e2eaa44dc36d1c1a055c5d18a4f1efa21bc409839505ca226c5d3498b9c1a055c5d18f7d10c63ec44c6898b22ae194c5d58cef020d383e99887129c1b457c5ce4e099f3205fa702c501025e05c26ebc12f09712e563fe84c120ed226e44d8ab3131a262c452489b82ae2e8c1a681392542226c8a38b9c82af055c52749898a0a26220abc1571612375c08385051c062e5406e87e1174e0b949f64e038a0a4bc26ebd08b035e06c45848de3149e2acc45f8e031c0a13e491584811729055e3d88107211606b4559834d02ad1ec628281af20f5055e7018dd702a21414527853111424bc42ac8b8d172a11a403f83cf02ae1ec46964e0591422e32701c11b02462e74700c6f3201137f683e88370cca11d496d4dfb85ca0e541b5940a8eb3199437e87589bf3448c3ab4df5855e0ea23fcc1af0ff22c226f9d07d0eb5379e96f85dd2149378e0d9838b0dd12d0e27c8b429bc314c4a854dcd88de486a6e4c4f900fe486a6e3c1c9038e08f241ac497106937167ef94ea9b830d3495d4dbf917e4f4c2d58405091e18226dec183203a06326cdce05042e37822f8c7050be21c52362c7050e021b126cccd991e0a3b2c0fd8e9c9b33366474882031cf536660fe820f1d7d1b1636292530d8535468558158971344445c4474385fa1d0a6a7d30306220cb400793a29a974ef41934d498e4a3fea688c34d02725192687d0ab2219341600d8025029e4faa681c34d284e4442680c7030a124a0c38a4cff9d9a084c75d4cfd9472346267bc7032a6649843af4cf38e0649149964cef8e06497262fc4f70272057262ed00b0dd614dc98591fe910b0e148a190450a5648a2430c1a7034a13a429592be90ab0084012817d24e91fe61c586e9035e3baa3d2c38f213e4d0236cd0f3218117b62d386ab0cb117ae02a83f101124b1c2f645e58a5a1c8c7d1403b9c4237dc01d8d0104c2096c3d285e51c52355c12a831f27761c3a2f2c7a51a02098412d8e2104aa3ef418e831f062617946a68e251c62370c711842d1c5617ac716822b0db117ae2cd81f90d3617ac68182290db30cc46fd45eb8d8e0fcc0a985ed1102221443087f90db20d4c39790108bcb09541898fbd04c2089c2f285eb085a35446a783311a9117ae7238e3b0662380a2f2c2551f7a089c11a83130bca38f472483311c09179612a8fbd044e16e49e4831303f20c74130825b0d36179467f8dbf1bfa37fc1f985ed02a622143fc832f28aa0d4a2f2c1f90bd6341c2f28d048bd717aca7c47a58076340412d862f04aa55dc7288e271c8616e47de93c903f208d41138d091caa380402b842d1ca60fcca7c88870f0a0cc471b83191b921b7e0a9802d0115058e2df81628bd755e443f41638bd24cdc7da403b9c4237dc0b1803b1cb21b7c18e831f1cd239240188dcd02a617ac1898e3c8bd712ac2ce85ea8dbf058c0188e590b3a3404130825b063a1e946a88d4302a60c7c1898d5b0dbe353a3d2c255063a00c42ce9399063e08d41898e251b8638c471181530dbf12ac2f5c10f0f49058e01d8e591a02098412d825502c617ac6818cef2776343a2f5c255271e0c7c734831d0626373436f8e3c82c738846fb403b9cb216741d68d0104c2184412d8e2104aa058c1f383f10076070c18e8de51a8e33f402380d32496549c6cc81f919fe01642df81ef0fae21541908df50d8e0c546f3403b82c60fc41f38e591a02096c710803b1b7a33dc6e38dc30466010c04f831300c637141988dbe8bcb0cc467f403b9c42340401d816304aa09846a383f119fa0f9c2ee803f01a6) (ReplayFast.packedGroup 6 0x46244b4898513ea076c0c190b5023655624b0c90b0e5a14044a1891f06de0e2c4738021003606e407788f301ba063c6d08fb110120e245bd956b12d1242e28089430b1200941b6890b12c2375c18889c713da27e439088f316f227d484b9083210e232446886d3069640dc40989690306513408d954b13092de632693c72781271e0d68b78933b1c8438f8a0892c3247c93d8922921714044a188e71216247c46a82e5072a5154404880b018a37f483f892f0a622674a5a89270c5e4ae2485c68d0a02239c2c2857f1bae1a2c48589f92322234440993ef11e5242e0d69081028e375c4858a090e3e42a408d81831cde40dc3de880b11860e543498736921706b43328e6e8e5b14041c588e7076a127c01280210afe252c2a1836d24f6253c396853302fa21542f2872312162552396c5010e59242e1c486651ed11cb600d8021002600949f1894b06da49ec4a785850b12242c85a8dc90da60754396490b9186204c1ca82e511b114064738501121625841d889c712a6402c4a38f7d10c641f470b894f1c3e46244aa4e1f86e21d6270bd19b1c2746444aa49c791ce140448589610762464c709870327b604d483b8fb110c63df44e385532016468c70b4e1386de152c1d88a092016384a4b0ce1f0282258270fce1f12e325c48cb89549c3f4f6c09a870312c225c4432907f1af525c698788d892c31c7c1b7907712ae1f047d8912120fe218c868835906b61cdc85a8f7d0d8e184412d88ad8b361b6c4568636921714044a188e71206456408989710aa514064a185011bae242c8eb892692171c7c6eb8589004a0db4188896121421ff41a5886310ca21bc48387fb206e41fc409835b030a060c39a839504b2046c369954b121525c648a846908e24264491496189de246c27a88c7122914064a188e707622584280892f06e24214369919121fa232427684ef206e386c48d45018e3e162401283110a02218c432886f20fa40dc83f88130e6e1cd48c886d306da06140c190b3072a099c08d834b13220cac0ed89709c37440425c45018e3e0ec47be8e1b0f661ef483e88c30e6a4644369850113d1386e28683b103064c3c08d88ff21061b4c25c80ba92c325845049191119e431c4e3c8e70aa611cc23889c71501258647383b12016386c70687212322421c467834b218e25842a990471c2d386e1b68f7d10c621bc83e8813232242cc1ca834b12e2411c50282e511fd271e473846b08d24f0c84c89c698bb0ec44f0900b13f92676381899d18b9271693d88a1138937e693d88f69287250c6fc4e1788e22782709c9f9215a27a2708c34d226137e66fc8d1121fe38361d889e9201628226fccd110e3e37e4aa9954d13f137e648b954313d137264a58c650a6221524a1c38b128637e470689531b922194435894b122e489c4a34dc9876240dc83f9049030642d46e489469c1b151c0a883b100260094391900b10aa251c0998533024606dc6e74df987620dbc6fc8e0d2ac240c44fa900b13b93836381854702a214146824df9a0961f0483f955106de40c482587c120fe40dc1d89049030642d44ee8dc982361b4c7df4ba780fe27562498d3e9287344480c8703128631741a6836d2166202440587fb206e41fc4ce89e50e3e11940c290b506b61cdc18680a904c2274e308859b13971b6c85b88a8933b40940cd908092874064aa689dc922f0ec437993d291cf239c4ce8943122e272c5d3834d22f242ca4e7c1232181226e27f889a9397273c4a1891711ce55344ce448f891e4a8a4a1c9cb128637245bb89d4939737244ea88e7133a0dd44e589cf035a141c0a385432102274c9f586f723aa378e4649037220537266e48dd7828e4f6a6e4c8e7133a250c32987c120fe1c0c8c489d31af742f482d4d7186ea43f24e5c50d1ae2250c2a4814727b64fac4ea86f71af6272c6c3d1971ef935ee473899d06ea0ec480589d320d21b4c2804d7191ce26741d88373215a272c6b1c6f30a0132661b08fc48a0314046eb4c5d8a8614149f549bfa8f637aa4bec385074d239e4be89430b12009418883790282239c4e983630dda0ca40c6811b203d239e473897d12860de462e89cb0e3e05042a08497031a1f0481b9121109a06141ad80b1019653524becc5d1396004c2c480250aee239c188897d122e04cc091813920ae060c36987b70e1e0ca419590f106c207a45a18607137d25f647390df03564ee44ea811b193225f406581871a0746543d94c9986c243aa62ec3b119312e9e1d8811b02464ec44e54ba38a46147c2754b97972e098c12e8ee4972f35ec12b8d749727358c6b8825f1b0d192609b8dc88c7f192431f4b918a6615625c5c61f219d2e1e282870c970b0adc1d24a498c224caa334c0f31b71183e3768e9a8bbf11f499f43d188f6232483f9493119a228c41d88cb1efe4484390853f09e2125c23290b52842213439b835b0d8e1b5c1d7860f0162092c3f287e710ea1e841e886690bbe47748b94987930e0ec48054a458ffa12fc8ea48b58e1e22d435f498789fe31724c0cd4f12f7459c8a748798382170443c48dd9e5a0cc479d47f98dda4f7c1b1870f2a72352c1d547af841e3b0a3d4c5cd0e2512d629c84b488a711c433284528f1b02440948489804e1f64530445182ae11444509081035e06b42828489141e056c08386ed244a458c1b68ab1156a)) (q (ReplayFast.packedGroup 6 0x1d8c1c2814e833f113438185470a124fac235909d07660ec40d1801b0026245404d84130bba239c19e84730cb60e0c3af851b033e248c2bf8906833f04d4239819f04f2253c499857f85c6477c353427989ee11cc40a419f88e60ec41da85850afe006c0fb819f16fe25aa0cfd1df0d4e1a8c168862f074a067c2218279058924562848fa0867b1134381846b034605740c888e700261624012801b1352247c48a838506222554284833d1f42026a19ec50907620ecc2bf801b0826181c4b481f700fa346c69e833d1a5125560ae846b089a06444d488e70346247c009801b013a2704237807f299e275248ac7030a8e4ad448f894b026e34141bc8914897b1134381854708d6068c0ae819111ce4094920836b0cb612f44d4891f251e252c6828139122b142451589c0897b1134235819111ce490432d87230e064f6425e91d7127d23968db88b58196454a41ad1970a9d123e32b93de889b239c235844d08e605740d18961091d1fe68cb9340889b068c0ae88e708d6123c226815d0346247c23581911352239c24780130b0a1624012802106f60c441c087f906c2094c0698985019635546c28d8107420d3c198880312d235b418f822b0e1d1fe6798834f1f2225a2226c1a302ba247c473844d12951cb606e872108ea1cb2247c92f13f211cc3fc446b891e11ac47f47f9a36e219481b81830762046c091889b13d111ae473815d0346235447984f7203202ec091905503061b4c81b916310ca14248db846b11c9183e1d88183216a046c09186d309722682247c48f233a0574479444d8dfa04dc1be87210a7a48bc3e087c9206e23443ad844d0c1e4f5441a89dc8c1f0ec427f86f31c35123e46a81a38b1200942868311122a123c2a490df0356051c9f586f70c1e23fc390837b12aa1d6c464907f0762004c1da85850b1a15dc1c081a3034e504c28e924b0ff2110c21e88fb0cb21ad435686b91169255686f88ff11ce199448588f68c1f2454247890b122a123c0d590df02ba239c2c2857f0d1625544f689f908ea1994390837b1bfa227445d860f13ea52444c283611ec125560d593b9023611cc46fd0390aa5123e0ae88e7091e237c247895502ba239c4b888f3232623fa4b8d2310f9223448c894c313f1237e4b8894a891f123c48a88df12eb0e0c9fe48df922a4f64009802101a616141298915279e123c0ae88e712ea2acc32d8b9725d6261446f9487126d2e5e9e780130aee07a411a93fe956724544cec703256525d61d883b50b0a15dc32c86b50bda10f428d9232891f24542478383002600844ba80d3091e1c0c9e783b1076a1614a9990250ebe17b428d844292eb0d8448a448f891e057448a8975133a0e6c9e885850042006c07783b1002615fc12980d3064245ec0b6932d26f20b2434586b10d5610fa4cec58500421bb41d880130aee006c1d4836101a60c848bd816d265a08e404f8603286e196421f497592aa0e741d0836100261614010825301a60c7c40189851322464c49b4803972e3a3c74382591acd123e48a8363122a4ed4817870f12aa006c01080ef0a1a16142bf899d15660e6c1ce817512ea4de434582c9048e0d6c4019121207a123a559c915276a40bc387801b004203bc28685850afe2acc1d0817512ea4de434582f504a60b3a559c91506c24ed4010870f003603bc2c2857f04a62acc30281f705892bb607e9324956700842c28253003603bc2bf9502938b3b7c1988f3e92ab0de41bd895492eb1434009801b0c0a180c04f8174922b0644473815d11c6245449f8147221e26a42398961a95a464248ac9a906f2530a485c1ab0e8522ce576818c8bcb0c848bd4501855a1d7a0aec19111ce057428088e30bca271c49f45e58a86062406e89750bca26d429991ed10aa11a438c8723137a1cb493d89b08bcb1c7c06e89750f8241fc93d89b108ea1cb488784e91af514066f0815c891f23249188e1282bb0644247815d122e179428087b1120517963d889468a03239c247819102ba245c00980250266150c1da849f004215fc00d853124f622847d4809d035e05f446c8855129e250409185010e4601fc2f289550cca33ea0aec913122e268447184f30272048c1d8818320ae1edc36990f1168605640ae899900e646fc4ae448f8312123c280c5310a0a150c24f8025004205f49e587031a09123e0c485050a86239c29e83b1201614cc24788a111aa239405d813709f20f3c24b88550e4623fc91787c310661bdc8d0448f91ce1cbc24788a10a0204dc0c587c321e222cc4e28ab318b922ce8f684690a66150c09b818b0f8643c406e872f0312215438c87230e5a383455989c88e5b1f2446887c5107619941be94cb08a91406450848f01ba47b423485330312150c4918915079e2154391892f0cca488c9e2419191661404485872d11ce05040c8836f24f6255c47d82e513f906460a0854306de14cc42a92670e4623fc247944501ba317450289c509e20642459c50112161cb447381410e3e0dbc012802102fa22cca22818d12ae1f0416d9037224241fc1ad89438e3e06140c18737006602a4066878926e922ce0a0871f0e5e150c1d883b5093e37e40c585310f824f2c81b907f030a075406286d31166110a280c9430a02247c485872d12c227b42c4836f004a05049188b7720560c444ab87c113f20d2c16d903720fe) (q (ReplayFast.packedGroup 6 0xcac60e87cb0a324d5462c8331189207242ea876926ea315a029c0c3006a096405481c3021e15b40e993550fca1f9c3e781d103b207e410981fb0aca1dcc0298c7f270632ca0e9c56d0186306465a835503a6335c1618c4483a7074c0fd8c7e83a70d5c12c80a9092a4ccc0e987cb0f9a304c28c87ed04963fdc30c8878983315b46574879a9b614522b6c0c3006a073c1aa830904b202a4250849f09b6133c60e832b0f961f4428c878f26aa15b40e493750496182c43c82bf19ca16bc2c785cf0e2921e60e48cd519a617543b4c4a1093e494a2b6c0a904b24d541988c8d190615b407982c3187515b612c80a90199030e65c80c30ada0cc4633456d8186311c1aa8c6f057e31dc019825901524d543f3878f06aa31bc15e8d76818732e443c876906aa306467582590152091c0e180c50186014c03182bf18a2309471f8033021e086c716877f0a3215b43b34c1990f21da41aa8c1905820af466a4c1986aa310c15f8c408ed332e443c8331038e136c2678c8d18321b4c3b48c8f19151da612c8247093a166c3b4869f0d3a321c6448079190a10147e04c2fa6ea1fa444986110c6d21e665c887906623242576c1e70cb6071c12384d909b6176c666828b273d21e632d887903ce2bb42e78e7b19992bb60e382470942127c2c78645273d21e657680a904b24d543f387e50c2a210c7de821d0436336c9c78c23063e21e46174cdb8152070c62a8cc319b600cc087831f1cbe3382576c1f9045608a4725831f1986308c34b8aec9cbf1b1c1d685a10ee621d42dd8444995f0d5465782bf196915b62b6824a8ebb148c26d875c9aef30e407980cc991f397c38940c383921494290849f0946175416081f7018648d260ec035041e074260ccc81191e0c7c63348798da6136c267871090e3031428b83b70a42110a03cc3b7018a148428b807908850d463c480cc80f3324c12c88710b420eb405481c7093a13742678e5f00f207e411581db06a221e408d84ab02e62ab40a98c19069a1ba243cc22b03f2324c12c80a910f20c7462c8c171c76312243cc22b03f2324c12c80a9198e18549aa87e91aee305c60e831910f21b1c60f4d7784b202a471d8c8086a3308465a8e3b18fd01e60e38e5f19260964438807906a232b443881c71cbe324c03c825906a235dc42180371d1535de10d8c2286a30c741458c4d182e086c421407984b200dc1d680a9093a1374267811b095605cc6bb831305162ab4421807904360d443748c1880f3070c6108c9d196a01e4087953f26a935de08d84cf09ba05cc24e8cad184635dc10d8a9e90e3324c0e3938f04aa3a244388e5f1d1a02a47f488170a324d546634e8d90e24e3c7448237006e324c745c0a9038e397c12a85a1075a16b40e184a1093e313c66383190c2a327c12586c70fca206c43a83bd0b760f9c31f860890e33a249c78255192621c46568c4f0632327c9bc8331190121c666284ab015221c440b851926e93a269c783b7018a148428b828b088539f6a4485e89cf7133c73bc4db272139d63c291c29cdf166410085bf0bd139a61f380a09cbf1724250849f0b4e491a72ac05501ee0222725c4db099e1c4a71fcc5102a630926bbcc4f02a6308a268c4cf09a135a62e0934f10bf217c3364d5f9e2a35e41308ee284af095c131826704b23a2212bcd5f1ad2095c6bb4d5f84b609946af4e3d84c6099c63a4e3b8c2a4d7c7e3824a9c6f00ac07f80889c6b04540994e319f2e153a717d5751d19042616e81089b2f00f46cb4e2d80564db24e0c4ef138138ae27c922a90c30e144304e2989e6479a713c59d1fb5285e3818a16878316941e04e2384b64d6a710c2771fe12e1e3818b868bdb186c2f64e1f89e651fa70dc2812775385e14692fc92b314d44ac4e13a4da0572553c2ff154d383623a922c9427284ca2143c1807a0f026fed29d2461344e7268e33043637f49bc8d129bfb38cc72682031c15211624688449bf305046de4dc9807e02dc0694da1863e55926cbc5a5259606fa6a3c59f1ee533fe13282671a8d0f2629a83c8907f20fc7954b0999fe2c24745820304163a4a67fcd9719fe083c10b8ec09b2f39dc73a821d1cf92c260fd8201161136160e592cd1b0a4e6c00d80e9029936160e5800d004202f40a64d818b3e4ca26bdc473267d05be285809702dd35b66cb8f6b04d23ada694c1db0c1133ee1f383e498bb1a249564ba7870e1a2407690f489cb1a240a3838701da4ab40d484e523b110562728414972f14340d5923695670324092818093d3076c11d411d823a1db24eac66524d5135626a91c08213032c08449c182463e3a428c37f0dfa21448ab49b5869a3f948604971891a42624b5c5e322e525561a692a0922b13dc36c48e785ca537240ad2550aa5183e08d86d308d515fe26a9400897b0db4a2a446b83061ef446190b4889b124c733433d87621bd49e941a39df23c6412d8f5e833f4ec419193d2832301fc2bf8509133105760c881a308d6113419e819f1226239c23991b710c63ec4918893f2186239c0c8846b033e0cf40d18913097a26d4239815d0026006c3078509013a2e9c4cc460fa36e219483f90370c1d15fe1d883b300e601fca548998833f11ac0cf844d11ce0cf4239815d0b120094a67838309260c447b28f4308270cbc797419f889a1c0c2a381a30a124fac0cf80250036) (ReplayFast.packedGroup 6 0x4be479647698392072c1634741a5be062a36ec3791cc11b1e42480ba8cd7524c4a1466382361f520e2c1c50a7640dc890907f109a51241ad87350e6e0ebc30980b104961b1c2cd87e50fce1fa443a87a11126198c31b460b86623b6a2fcc1ad265d17ce348869927ea1cda2f5c2a31df116a61c393ae8b4706dc72c45658b26183433585e6892b1c0c28281d50b521c52222c183254a119220bc5d307c90e5e2d98416851717341f2427b85be3c020ecc27b0da60a2c8458451035a07646fe8a2283b30764189c36d288d0766a478b7b03b24a74329428b8516294413d86d306260b9493d8ba8862711444c7899129ba2c2ca05836b288d0a2e13d86d32106114213dc27b10860d2c145908b035a40ac511428b84f6210c1a584510e5e0e2ca47828b211606b449b8935072e2c2c5c383691e3229ac183428b84f6210c1a5902a84f7271c0ea922508a209eca6e94df161509ee0ec8b4117520b9452841d9960e0b9451141d38d2652ca0e8c0a70f1e033406d811f0ee5014e0ce81b8800f33340ec828b03a60c4c2228053000e324c2fc85eb19d6159413d862103a21f343f685f319da507405e8c4501e6168c9b582eb19221a5c0f9849519c517ce3a091f08acb33ac0e887d310ba17cc2b28ce28be717cc24a45eb80a6076414581d3062611140e887d3112617aa2fcc1d90516074c189844503a21f4c4498053000e324c421827b0bd733ac673856d8b3e548a2b2c5991fdd11161458c7a86270a2c1318c7a8517014c0038c9309b2136c14583130aca15b422285208adb1594189828b03b2014c0038c9309b2136c222856c8acb0c4c14581d900a6001c6498565108609dc2b6ccc5198e330caaa860d0b7a164c90685e68acb136426d82550a423ef46278cc7198616cc2b28cbd00661a5c0f485db00860acc6118c3f01fa17aa290c2671989111696c85648627133c73b828b818a148428b828b0ada110a145c0071926031429085170aca09dc14585f30d6a3ef421e428b800e324c710872f04ee18842d681cb0942127c24e8ccd06260c7ca0e800d03d217e47e08c5b0066337467686dd195507660ec81fb040631ac0ec8207040a080c0038c93184232b4139938f1965076664881f900a6001c64981d90516182c15985cf092a38f43b4820f04224de46168c151856029c079862b0d261f2c3e687910fda111406f902b05d91da62e784951c7a0acc24e8c7718721da44488c750d2618344388c71262a306c10d8c6a90e3167431b44958396128424f84948ed303cc05380330396128424f878f103e1da46388fe9019a31e471e85af0c42163a3b4c78f01e6029c0e584a1093e16ac2c786211c7a0332305c28b0b2b1654107821319651656639821d18d50a2e0fc828b26ee001c649828b0aca07e42ca8c2304e63ef44388c268b2b001c649828b0aca07e410d8cad04e63ef44388cb08adb148424e85171f82101422045658396128424f86210b66163a145c5cf0516086c10f8cb28517173c1458c29043a3082145c57103f2001c64981cb093e128c0218063271207a20ecc007192607640fc828b182e086c626428b83960314290849f0946145c0218063004e0934a8d8fbd0b66110a0ecc49d03a6311c13182130422315460b82b3262a30dc62980a701e6169414581d8892b18848ad4357840e4d12145c7d10f1e0332029ccb9000e324c15c80071926014c1458331066a32ec1898ca085170ad4648405389464f9c25084a3285e001c6498053057609ec12a862703960b4418b828b06ae2c2424a8c3918ce31d463980f30d3a4c8224acc930396189c14582bb183a1f2c7e784950aca31f49a28ca48acb0cc419782b91905125661e833118750d5e00382b51925014e0038c930c4e072c1ab949506560ad414582d100a638f4250849f0e8216bc33a91f086af001c649862703960b4419682b50516014c1318c6c8517128424f925a80a708f45848842800f014c6668313000e31ec65c8259183a1f2c28c8a4919cd074e01a8033188d001e0298ccd062e073400384db099e323a061c7ef00f3220c2f3405380a632aa003c05304b202a424e84dd0186074c03c8313063e329c6258c7d193a32a430a93550066170410187e51c763fe43b787a3183e30f419a934b1942001c630839d033a06cc0a881270956328c7e0931522522bb4421407980a6327c0e980c3063609640548247093a32046638cc9195a080c1458e3b1986308c03c93151979074e0618053292a09640548ca718fa31a49aa81fb272d030e02982590152030c6278c4b18b231341899355092a311a061c05303a6096405480c306ae15b418b8ce9196e159463c456d84b202a46638cad18da15969aa8495a00a30721abc31b06263322061c05303a6072412384a1093e0d5c06183131986173c11585ad00f24e7c2c78cbd0c8a3ef2061c35700660964054849526aa1f943e78565018631aa2b2c259183a31ea24ac1c904b202a4250849f196a31dc66f8c1d0b9e1f2c28c824b0c1618442c785a719c90d5e36984db099e473a145c595198e32b49aa956f06ad074e12c80a9048e329c64f93550fca1f3c4418c9d183a31a418f8ca9051632942de859503a50a2e18f8ca90392173c11585ad00f24e7c651828b1f790d5e2de81d3843a3fb2061c5a303b1014e02980c3039e0c2412c80a9189a)))) (q (q (ReplayFast.packedGroup 6 0x1b1c56f870312fe2b7438f8c9d21a231743fd8acf06b611c461d855292ff475c6488a908fe7048455d87f315be430c64e47f386da1a3439091930fe642544b0945f15220d2c46488d1030606144bb9121102600cc567835b072a11cc107c0a91fa50486090820e923748c45974919a0fe40dc38f8c3e841f083c435886721e2219481b8cb107061c0c931815d017651244b2897f18be321c421420f99622b6c05d85df155a0bd41c195330d12246c48c83832a6619fc3428c8721762bb454f870f0b5a083a658ccb3196130fe0c18735187e32d41ae4cb3817646744358865206e512443390f120fe301c6598b9f18be32f4604836116d2061439b81db018a4f82658cadb15be1b1e8c888cf218e1b1a090d4cf23160bf41c58cc709ee21ac65888650752048481b86e9030a032c05d4cc7997a0bf456f8add23260dec8c88a9111920e0481b907f02423c7c0c2873704ce2ab2658c3811961330ea278328997b1c8438f8c0899730c242324cb7836a0c0c9e84cb5848e328a659c48f0176177c5cf43658a720d9432b9406954f193c18188450c0a32640688aa699631ff44318fb120fa48c49674caf817632b617293f1109132ae1078b08995311f42398bf0993f18f4a9d4c8f831230146478c9e994f06e472c4ca588ce0572651d03720fe061439b80c5282132862c78655287118ee31d870e82430d84a01411d8242047264fcb2f0ca62f1a643c7032a661d7c342867f0e52321a64ecabb1522194c1b994710f823ec481b8863030a154c08080ba991b0d346464c918ca6323e7d888630d8d32361ba90c49917032c0bf4c898196364a643d0bb184123be38f88ee860b18141824c8582020e5220ac48d0829143e88a850f1061320e27c808312d50f066ea83c0990310b445f4c239b263d7c1308ef89727308c7768b9304ba3a8263fc20f108531f602b85bf259131ee7f5934498f3316478c4c7784561eba62ccc591df11ebe2e78068841f31dc10793790f5e3c2c0fd8ece8f5f07f43d74c779d463a5c10d82031a2e4de473f4c75841e3a8c74b821b1a2d083e63a8d2d041e349263ac2151e4531ce07087930fe119b62b1866c98e33be4a198f1888bf0ecc1da845f02b931be05b900f0c521d2a635c37906f62cda634d231153119d633d815d0ce9319e008802302664fea630c1371a1e53fa62dc6ed254d316612c8d9298af357c62b8c5904b2363a62ccef518af099c12d8d72829b1f640a64c559f9e4d7a131cc5519fe37c41318d5898ab3794a398d4c985b00fc6ce952884af095c6164c53870224c2616cc2d18a609a47404c539ac2097c6b74c51a06e432a627c5d70b9a2c22626c01d001e034a625d2130f65312689e9230988f16b43874c459cda0e847934c439886366c6ff4c43988639240fe8dee988708041058de889ab13548cc4c3f8236503261cc53929312bd628e85f895e70524a4e4af18a6a13fc86447538b361d4a499d053023640ea498c1ab028e40fc8da47c98f922bd4331c66315f630e4543871f126624c45788aef06da229457b90d10ff60d6c8af8af31efa30ee432886f206e41fc4099493187e0e52578cc39150e198c57d8933126233ba331c71f06f643f4a2f84f509de060c578866315e530e627b8139187249cc57d4c3989ee1c0c80b8af30246412482b87b7206e1b4c878906d10ca1c440ac84af0a9e14241f78af096cf0c244b4d12108c925961b089748f931cbc3e4896512d22d9c5a08b6e96cf0de40a092311b7a2d047d8811b10c63df4aa38b6892d355249da496586f22d9c4b2884312d20de438f8141246236f43e0811b206e44842f7907f030a1194062830920620d8480c8329153e1b4c979873929a211a4317920096cf0de40a092311b7a2d043e0811b154a4484a6c846516d20c2427f86f306520cac1b08da092d32a84a6c901916c925961bc8141246236f498b87c102361b4c83f9493299e2a8ca6c90d716cd1f2661d836904aa30e44b2896916a64084329811b0f92234484b8b6f18822dac4528aa12ac2551c5b24c418e3e0de432987c122420d6c83f903729ba30fe172894298732d040a083791b7a046c61e895d12b62d643818c3f16aa229454e910529b2146c61c4c3fa4623ec443187c120fe0de42a690ad216a2d349718b50987b05041bc8dbd24621f048908465021e40dc0c280330e3e0d6c7d8907f2a9a434485690b50e6e049c2cd86110f4f18dc44987a68e3b0de432987c122421194184907f2042046c38e4c3b82821c7c1bc92311b7a1f0408d912120fe0d64184871c98732d4427f91068e3b50c485a417788be118432d80d502ee1d6a20ad09d0c0610521f4c71d07d21cda61bd23b247e05b2616c2571d2a3b9c12e8d7c948b41f48638a44985745dc1c74c29a35e5122613ce35064d30966128c271d0e09846b34c2784d2097c6ba4c259b2a3acc12e8efa98472e4c13082691d050c1691283050d8a1c52610d23d0e1d307e0d693b8983b1a3c9b94c1b8b3a00dc1de4c198d1e483a10cc59904323dca60bc25d18d9305610685d8982702a40ff825d1c75176601585d8970f00ec6ac8e1d04ba37c2581c5ad046a1822576c15d25a61a2a4c8c25b01ee388c58182ea931f53bc0bf43559a5e34741aa8d26926f1ca4395905f223524d6719839d1e3121e6a2090b490e316fc7fc47739e92) (ReplayFast.packedGroup 6 0x11941ad8185216a1cdc1868611015218cc4e54399a92644bc1cc40839906020c7f0882c93af05240ba43d596560f54600496992d22322474cc4b030922160da8e58908b0d8c29c88e882ef1c841be81768d8f1cb49e2455181ba0f3c23785508aff1c6c287c4f9079e199437e850e87ab2d0460143658afe422c2bf83d5035e0d9493d8b7716590d961b2857f07aa49ec60345c78652453414b457f82420d94601857f0d8e06ac442457f8176048456c83d517fe15fc5cc864f060621145ee807f0b8e34ec55380a08aff04841b2857f18052466601888596ee2caa363c36518060f545ff8b770e862caa2e3c12106ca300c1b08b990aff02ec20fcd0328910d961ea8365258214c4a8580bb1142107c56d8b2d17be141470191eb0e062fc423490bf0c91107e2bf87e086cb0f5409089d913ba2ffc363841f06ca4f3c53583aa86cb048436385c706ca2e62363c41f1cb204841ea8bff13ba276482e86c71655107e09083d517fe107c1c186dd110a2caa20fc3d502422ffc4ee89d9073a2e021eac38b07aa107c29889192116542c1b086e89233107c29883d50d1a2284701908b2a1605741ce83a11232246e28293af0e06125400c8581039200440e387150c12027411d491986c60e741d081af197a02ec16e85e11e3e2cbc1be8c08883f04841ea836106c62e64600871f0bc202ea1eac41f0a62542c1ea48a982fe20568a4810c87ab107c1ea908a873f3c641cf8f4887ab0e2c1ea86e9083e02ec16e81af1c063c640ae839f1e920dec1bc8661928a4ebc59845c783562cac05d856fa462032c8a887c0883f04841ea85c713ba27642b7841e8bc3524489394488b8f39645cc856f18061c0c05d81b501960b741c292bf1b263c64a998729189a0a8c18887728adf0dec5bb8b2b09870e047a443d5902a378409089dd13b220541ea841f99de300a1eac9db13ae14fc39091910dfa0dec46488cd206e448483f848f1802119485a873706b60c2418686d30c6618c419383290db6076c08d88a916ca061c2b780a90cc207b42f085c709860f5420f884c86cb06ac5958b772462300c3e08365276a41fc85e8c00902b246412a8814923304842478cbd1232422c6018255180246441bd88c9206e448483f846506b642d439b8309061a1b4c31983290db6046c454935d030d246605d812112322b7c60181390a6214144508e0323d606bc5f18bf308d22cc427c94151bce192248cc48f197a048448c88a11c0606bc5bb891b16362c9427c8665079e332c418491998024644464912105ea24624f0c2472821257e3178c9892372b640d78a90915b1c7c718481587060e2c4ba86e9074d1fce92a94a6897f484c43194a7098212fc89646c7870a2e02341c37128a9048640a868302421fcc36388ad06da257c05d8cad17361394654933e915b2f1448d81068d8f1fcc34188150242054412a86c706da257c05d91d7195a301438f84e5195222b42a9495f86da02ec46f8cad180d237e1b6872113c11b1e2a58bc50d8e02ec424886511be139483f8bc7216a1b4c38f87370c5e40dc0c1811b030a03140a3850d0e0648ec389931526ae10fa46fcbc523ae1b1e3638bc88fe71a0c40a812112be1fcc46f90c306da32f405d89e1173e279e06582d928a922b643188650ff640dc83f8183030a1cdc85a80330f4f166c3d347f38fe6430c40a47a786b60d6430887a72a391fce0908683102a257c456895f197a1fcc05d89e1181225dc5f9930f10c6219443787fb206e41fc4098359030642d4ab5830902361b4caa58b6893c342544b0945f11a206144098c84915b32f43f982550d1a2f1c5e491911192448483f846506b6408c39b830d0c2222b24afc9e1230a0db45bc85390a1a1bb48b8904722821bdc8d9895f0e32279c1a5908893c3193446fc10712ee02ec6bd8bb8902b0484341881502a2237c4f0825506d22ab41b68b95165a2cbca3a871f225e52425cac71d191d2ab65888bc7178a48c438f929b292127864f0836d155a32bc5964aad987a323a4f0cb11178e2f141bc923102821c7c3e08fb11b7a312481b912110c606142328553006602a4a8e847d1fcd237e8c488de93bf146c293843c912b0dbc44a839513be061408080f3214d277e3d990371f6221945ca481591be152c2a3850d0e062dec88281b90a46458c2f8806d1029246e2ef80ba91bf152c1c481b91cc21fce1bd836d17911a0e09087f321be1a0a01dc03b21d11a0e09087f3299e4ed436993d911be1ff42a984f5017611f465489df13c21a0c5ef48df90c621947d8907f216a246a40ace0b1c9a4a443728311066239023f9c1210fe630fc05d8cbd102a2ab4829811b1922301c23e88de9923414c08d837b290530fe3f980bb187e051c0d58b97091e30b46ae80cb173625fc5cf4c3f902a2ab65968b3112ff11f44b04815a326301c23e88148fe7462c05d87f312162cc44b0847308f22c949f48b1a8fe732f48c98c0906f248c462487c1048e40dca248b9f06060d84651412182421fcc4bf8aad2a9a2f1443588631f6248c4aa68b1110ce43c4432907f206e1fec8eb8bc70306061438f87350e6e524408d80c50da618bc08380bb18be2d4461dc2f303b62b3e9ee832a955b1fcc0908a9fa33a55345e4497f8fe6048443588631f624674aa692311792430c58847f382421fcc56d8abb06da)) (q (ReplayFast.packedGroup 6 0xd2c5b08b5b08ca13c419992de92a30b7c07e8b6116b613c48b9494f8cb60e4434489d1145622844e1494d8bae460c4a7894d0e06143438a85dd03aa1b9436984950a8e0e2c82f92330a36148c293872b21ba34047d48559247a173458f846915ee059404082df0696347c6959079060e0a1c1428a428baf460c28687032312075424a8715145e23d447b8a810dca33dc1b581d50da623dc47a849520be48cc38f86531a0231243e08a65206e17bc83f84f1030a1ce444484ac841f312c107806e8627474c0ea420f841e0b940ea86e52312460ca6e83128733125c1c7834b16ba4bc41ac84f116c60ccc96e431385ca075436987030a1a1c5424a8547062625444a983912466146c291872b21ba34047d4923d0b9a2c8457c81650696020469643918d12057482f420fa306462424a81d50da61c0c28687150dca083c59288fb11f2417ca6e923324be4fe2107c8d911ae28c482f90b506da48cc461872b102648f48b48a2080df312c0378391041e13bc2eb839905be0b644e24a63a1ba48ca4e2d1890ffa218c4328fb10ff640dc83f87698ca62ce45838af70cd7076c5ee45d7a8da28ba22ac11b018a0a2e3178ace841f083c27787fd10de204c8698865206e218c41b87fb070e13946eb81470a1a1c0c2a382d105be060c0c2836d0236040400380f302e613ac8e284550eca1da414587190e5642ec1ad85d7048e0b1a22ac3cd0cb61a1422a83e522522d82107c4ef23122a043fe886f1026219481b88630ff6060c0c2836d21661c7c09283950696083c1ad439180de312c1c884ef0ffa218c7d887fb10ca40dc83f886f102619ac462c36d195919ae869918905b6194c5cf8a308723312c1c8806e87bb0c243354391872213bc1ccc7fd10de204c869439189de1ff4432907f206e218c3fd82e505b646241c88b9f27f10e468c483dd05a20e1c6eb850d0e060e443b2876907310f7617282db173e055a1c8c2e505b60b448c48dd7173e055c47c839080df312c03783dc8be741fc53543dda312328c8c48c0b14f627ac4f6850d0e06051c272838706da0f7416885f30eca14aca2381a90da603a414545f394f60e2c1ee82d106da0e1c272814713d627b438185470d0a19fc15482a3055e298c5b583070696095425e8f3101920a1c13f8dac87bb0db41c3918913d627b42868703071617cc7818f0d06960da41ee8b6a8be70e1c4f589ed0a1a1c0c16f82d916d62e841eec3910eca0e66395872907b90e4627281470a1a1c0c2a386850cfe42ec1ee90070942371427589e901220f92037c38b189601bc0dc91890be627341cc8b3516da0dbc1c8865287331f24a6e834b17e60e647128e431012202c582827f118917ce625806f231217cc8c48a6d138a537459a49c5a9ba0db438f85e1072a2c14478c8091016076c462c7fb206e1a9683f8bdc8be70b6c1728a7d188228b2145c7030eca2e8c291854705150f7691e82f3118901be1c384e52312375c0a3850d0e06151c35287650a461c64295872b0e522e8c0d480d507ba27340378a6d06da0e54404880b101e1fec81b879906b2060c4e2811b247601cc08584750be62fda145c71319220a2a1eec8f114da0db41ca880910161fec81b907f07ba071c5ee89f087bb07e491e87130da642ec2eb83dd09260e54404880b101e1fec41b903720fe1e6439a8bf717ce12f41ad944908ea55740638edd1c76042a536c36d14d923c616882db05ca1da4525923d118b555c38981f321751a966eb814723121c0c32d86850cfe23c44e6836d0a1a129425e8395018a202c407903720fe228c0c1811b24761a9438986d3217642d44f846a58bba4c5435386a508d22312536cb1b14f9273617282e1147523c633f8685070e13946eb814723121c0c2a3836d11e20b9453189f1139a511c23a89e70da6260c80382f309263c6a531c50d21761c4c803923d072a128440584eb206e0f940c1811b22f923c633f8685070e13946eb81470a1a1c0c2a388f114da42ec3899007247a124c53184a121b611b42758f4507ca0c548be4ca984b2250a651cb3318160dbc1c586530e3a40ac1a587c106d22dac553d037224241fc5534c9d8a4a06821c8cfb106960e42335c66b0e3e0d7258dc71f072a202440587fb206e41fc58d4c8f8f922db2641c7c915f1312e6418c8f18960e2c64e81b32115327649189210b51312e6478c4b071606cc7d4851b24664bd42829035055a38cc64cc2db05ca282c6208a1c9897323c1c3870318ba05748eb87030ec632641c58c4b06da04947a48f1f06d20a8c15782a9050e09fc77e8dbb1dc23d9ca958eb499330b9446993ae98970db46ef8c4b1e91323e09c834d2a9e419a4dac12309e626d2641cd111906323a648c7030a1254c43894c8f991e13bc3fe886310de3ec44098c910ca6434c1728a949923194c5054c8f94322a4c4738ae0990b0d347264c838e060e2c0de83870ebe1d8c966852b0e52069418882bb071606f497349b585ca26d2625c32103a930fe32b913a987b1bb48e34bf3869650fa5eec36d14d52e7e1b689430e3e0d6a36cc12309e61b625cad0b121812e06184835d04c2250a5b4c71f06da2c6a592d4dd05b6310258dc66b06b5255609c8954955b1bb40ea4393869a0e4a553c1db14d71194aad818293b70dbca2a49cb8e3e0db41cc90b31012202c3fd903720fe) (q (ReplayFast.packedGroup 6 0x41fc81e8768827714140a381ad1bc6425a06cc37116d223dc47a8489183e28f408d834b28ed035e54189ff1406125c11181ed167615041b790af12ae276c1ca80d901ba035c09d80c91012202c3b684c520fe0fa43cf41ed83da088e16f82d916e62ea45008a0503b6122459d865316c61f020ecc07500de1c7c24b8b490a7e0dc40ec89e704460b7c5278395288e202440586d50ff641f4403907f284247541d7861329661bec3a9422380de01d45a4837103b2279c1b89553212e2ac41118aa283b3554c50d407580ea0024037849703b20b84172822505ca0db4a6e8395167a492440542e1950a0dc447d88f90a0a464446788d1207a204c3299169146228fc60f8147035a3e2c04a878c83b301bc24b85d705ca0764112c53f06e21c845279455072a279c32e8665018e20243fd88070efa0d6a0ecc9b515d501d603a8c91044a01d4004837116360b8416d8b4103b2074c0c1811b183e28840ed91910d4a23220e9c71b0f661ef40e94489828e06b4a288f8b25220244244462b94c2009a112c07506e21d5c58d93f305b646445078223954e232203ac8fd001201bc03a822504460b941c5838906da0e54404880b0ff640dc83f894d03b2511c23281830da60c2408d94dd15f629ac194834b04fe3c0a111c2e507160e241b68395101625340ec82f31e3d01d6172807503db307c08d8183206e202c869407591e20b944da892d12522a9438f84bd06da45a41a585e10192031ca2388091016203436a86d70ff640dc83f87df06b611940c18737061618c49ba87e50f9e21d43b6862b03da01d411148f185ca26d438f836d0bc20e544788ab491fb01bc00488fd164a28ca47ecd11143e06b40a388ff11fa307c948812d0fb22bd657a81a0995302cc1644c8ba2aa0c92625c2f328352da65a08a2e94db0dd442cc9e708a11b6664584508cd7033c06891db170511062988299088611042458fc0844b01bc17294dd136a2a62004c6d900de00241128c111816237c540422580de08946c388c51509089653e8c0f039f0b940e2c3750ef5002624b81cf0e3e089429d84ef1efa218c432886f218e1fec83e903720fe204c84b87350e6e2a0c50189ff0da61b5436b836d214211940c2944d0e1e2acc1f486370ea60c2c19981c50662031c2ee889310b20f6400442258e3e29ec6068371212e421c4f388c906962e8481b912120fe19ac5b541cf839e3df4432907f206e218c3fd88c516d1073e0e78c9114da464416d89cd1192292c0ed8b62839f29fc625836d05ca051c4f39447072a2e9436988091016203438787fb206e41fc3ef85dd030629ac08d81cf03b648ec5b7807306960892651cb411459324617294de990b0a8477c4c4b94fe239c59b4a43837a396236cc06f1486134c36c4a4380de312c521871b2aa6425c1ba88d120fa204c868839505ca2862625cb5b071606f46428ae5118a287a36ccaeb181e304454286d91ef1310690c9172985f0d2c8434ba396ee361c59a4b9f981a51b459d4b63a06e1a9689086a496bb344457544d39b0e134a532cca91021290e38d8a4306ea29923abc71b20920dc43d987bd1636074e83e88c303a61d5a5adcc0d20b22ba2458c71111621c525a4cd1115d12d163fd903720fe2e7a258d08d09612bde2d3901a959f1bf429f915702823eba4e7c4f3139d2b1e5498a991ae22a5a1c9c12309e60e4a532c4ef21fa428c1a68ae894873034aa18ae093a319dc89a49c5872a202c83f88090ff61c7ca23835b0e6e1b5c61749c383b625563e085f3a06e44842f949518caa4d1a169c2d322b9253e1b989e6871b3d241c68f3a812b04b404a494da06e5122484c531090246a2481d10d20ca38a2480c38712024b340ae814c92030e1c62e80ed09d2069a107c387059901be037927b00de240410743c7802e05141e3490192021c0c82d838b0a1a2dec996909d031244142938903114a0044810811b120f06e492649038766004c0ae8e130cee06e435a86bb24e2119c92682b706420c8c149849b18fd24065bd91890e0642748618c831206240445249038716006c00988d9128206e404f80810696341a480c94906da2422107c06f041e1414381838b218651648bf420f841e1c0c03791050e5255844808907129a0e640a0870324e2240c1b594f31c2525361c581bd1c99241e381838b234606f4302838b0cf20bec35f8e590c9e0da2480c4a5244a2404483891f06e624261a590a292071c0c84e8ac70da6415c0c4838b220a149c28d81b724e20dac4818399028222cc0c684690f8240dc2f78185095a03141db843c92071c0c938836b0dca1bb41c58e4306d20c7c17b90a3123a2a845a494ec9203008c484420f841e01ba2ebcd111439134e6888ae287330d2c5504023839a004401181c702660caa107d0c312022554481870324e2430c48091a309de083c882872b0e3219e4922839909a6175c38749019a222a4a2ebc20f0da642ec2ed82a50d7e1b0c317846920ae2a4c7188a968733430c691820f920255344a4406f989601bc107894d03aa1b948c485d72306143432987c1206e51240ec92f1092a0dcc0a0894f0e061c541cc80190b02007c07788a1168a0bcc304439982ba12541b981410ca61f0481b894f2466146c2ac84690e561c640c28fb110121f0c7bf91210a821c0c38a85dd247a34044a8838f0732) (ReplayFast.packedGroup 6 0x76c3e4461380de046459e8b3700de1c7c7be886520fe1cdc81b818510c61fec277836d21462044535834b04ce198c0ed8b0a8baf43bc9a145658e0a1c0431f42d38ca640a41694491aaa62cd2244c4f12989046603780090482046424885650716411c326815b291e12222b2c4910716411c326815b01964634301948f23021594309834b0bae2d7a309c4910716411c326815b0196523c1b68c2a8baf11e49df456596de0db41a58c2a89a719d41da928902b913161348d5289230e2c823864d02b61434823864d16f2192c8c3801f0022071c0e588db01a60d2c5c941198482002408c8147035a17e428e81a10922143460f923700be4dc491283211cb10a564649096844b40dc2624119823209040048d87044a27d44f88a7d06e21c844f39191210e055c464834b206e2db40c18185023603143278294844b08942698d0306e2279c0c181851566031c08f83710e3614fc24b86fd2322420c87388c911961b5436b84a90696448483f884d12c6259c1ad94b30c3218ea269c3710a1a181426287b30f7a41f44618612898b0dc41c591912106232436983f7a24241fc2eb42258716464484190e711921b4c1a59037224241fc1128a3b098a2f7216fc52503510466120800900de0fdc08c8a0714122a141b684ef12ee2ff4239854f277e219406280cb206e055c0c1864f02360a545ba834b05be1e9214ac2f7028e1434302809503b645f414a823d049a0acc1588f82823313bc03781190aca13bc3fe886f1026219483f903710c61fec433853b092e134c4b6896f0e3e51240c18185216a42cc1b684650e6e0d6c1f48ab3023e031c36a86d7066618ee9ba81430fc9046612081470a1a0024302809505f6371c31d80ed02ba04643ec463b848213bc31d8564823313bc3fe88630ff6051c0bc812902320c241b684648c770db427787fd10ca40dc0c184ef1022428c3fe886520fe40dc43187fb028e129408d923b2252061485a8bdd08ca03cc2558fc104520cc46d345658ffa219483f903710c61fec38f818506da29941ad43f780de303c0378a7f06da002434683f716de0d2c16f8c291856031c4e243f780de09044fc89f714fe1c7c0a3850d00121a340fc80950c76035407687d917f205e40948119247644a4184807317d2111423284f1079e11bc3ff88010ff63dfc41d88bb07ee0fe4aae84ab0b7a159439c463b85f6051c28680950c0a27e44fb8a7f13ce2e940ed823d048a07c40f98099111a0afc1588977028e14342a4863b0e0218fc14a80c5030a033c3d980270ff605e40948cb9023118ee3898dc50de21b9431f939e8c2747548d5902289a70d2c89b43d98e3630ba120c00924f60024037824109a6361c1ec86ed123e247494f44d387b21bb429c892f12564504392863a87b3192c29c81231b8204e44e7834d0da6240c3d59141076e40dc293914b08850906037824082871db443a814307b220ca120c24109a60dd41c5871b2106554c84b86d3210e23244679037224241fc8638f7d0732175e1128a6b098b076c1b4424196ba3444572871f06da13bc3fe90a31022218c43282410ff640dc83f835b030a29ac12c81db15690e4e27484d721060b86369871284830d341a58aa4844b1c841b882e10305073e37e926a80eb14e48f740098012073c03a806f044a46041c586ed07120db41c984c50e5e3d241b3845105b20902262cb77145d0e4e8b887010e0a46043978a0514022cec5419457129e1142112c075039e00240378b4906ea1bb429985050e5e0e4c50d8923124221641b387c72429073e03a800900de08940e784c50bae2e7a262c6131b0e051c3768c650a1a27b44f5837113ce13145d04613828e1bb4632850d181a28145008f7d10ca40dca248ba9098b0d9c2628c38839f01d403781cf16b5089603a806f044a2a0a2ebcd8716ee2cca112cd8714f5073e6888d8715c1035e40a944880eb035c172800900de01d40e7918106da0e2c1c4872f072a3d244058367206e512422841cf80de002406b81cf044912260658682844b089437682e5091113161b386ed0a461c9c392930503ce449487787a889130d9c1b683951012202c29c86570ff640dc3a681830e320b8608d8cc2844b0b944628ba5019612f203ac0d70012089403a42418a661cbc536837506ce0e543a488090e3243b2112c72f06da2164111c657242907b6158823a81af002403780d703da47b423491810e5e0e2c8c6838906da3d241b3845105b651d4a2a8f1f101e0c1c1179361046a228c12082691d6907b6004806f03da3df4431907d232207b47be886f1026219481b86ed0306046c1b68bf328ea29048e38a5083db1bb453f872106e2464484388c911a20d2c81b88131476060ca3a811b238e292a0ecc6fd13a9035e004806f00ea344450f872106e2234c46a85050e5e464484388d10696204c376870f141a51d438885f708a21c04a2b4075801201bc68880d700e903661b393b281af3df4437881310c641f45f991911efa21bc4098865206e2a941b6818328ea046c61e8ab480eb2b941b691910e4223244689087206e204c1cc86ed030651d408d91c7155d002603a80d7150201bc0048c1106e243fc57380d916e20b7c3bd40d9982203645bb8b3881b327ec4fe848881af01d4037800903b2035c1b880d913ce04ec84b94df1192233c16f90372242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36219ece1115c90b6e25b916d02362cdc38e8a92852b2464120d01923122ffc5958ad90ca60d347d88809071646240db902506d60e3c16d8b9906ce390a112c6d31f59074e09d800903a609048af82950ea2089214ac121180627744ec88a4848309043a8836d052a1bcc19e84b30c750cf63a8833c86db09043a8839506da1bcc341836d2aa61d441ca84b30c310db63528a908483090414a914720410b668a38898852b04847088ad88483090414a901906ea2a6214ac6f309fe0e544a4894b0e061a8c89f849084832cc44a382411655074e09d800903a6457c05d829529ba0b940908bfe852b048459541d38276074c14a82d902820dcc818895719322b9a16cc29522d62c9444a8a1a852b0a5453e8ae318160b941a690d8852b2c9416c41d3827600240e9829507260db41ba84bd15291b6662887c08d4713fc37785fb0e1918ee31d916b15d64d8c565463ba0c2456431d4683991a2a5a30cca8d09ea2b1a19ec33d20560d345a08ae48923437488243d58d461de444f851321d10e565498491166d0db61c986f309660db21c9d54d152d0db61ba8a95151a0db438f84f50a9a2044868886505b62d121bac6f309fe3eb431f433d9c222b8a16cce1115c10a5609d8a93166a18645994241928a2294aa68a90844b04841ea41d382420e4c7088b2a82770024112813b03a649ec8b6811b2302406414a833d0e2e1cbc16c8240867b460480c8295067a14cc8f683952302406419e853323da1a0c49583748d070db48b6811b0e5e088c36c834d235d0f6606588a8872b0b945008374852b45b408d833d0a6647b414a83750e3a234a1bad00b0dd625642158745107a405a14ad16d0236287c541836d069a0a541c7880d21e2430427c94c714d10a5639782db0483088c22841d3a4f6475c8c080bb23da074c05d83750e424644aa188d115b6204c9f741d3980e2b7c172836d069a04e41c7880d21e244442458be28277089400481d3035a413c8c180bb027627944f18c09048249ec6024241a04e37ea09dc0bb24f6460c0a8813b097a301a0e9c2250482074c93d9019052a0e541b8872121fe2b9c37e82e522461d521cacaeb18220b941a6813906da0e3c40690f12222231c5f74295a0322a1487f8a1c83a70894120800903a649ec80c839507b251a414a43d9897a2ba21cad4690d05074e112927b044a40640e9811b1c01074e1ca8a1f14360dd40e94395aaa60e520e9c18303a62c6a1cac6191505090600482250176090456e927b180a0b9428290ff069a04e41b68c09071e1c0c1c3880d0ebe43c428d91110ab2122c5f04241844a49ec00480bb044a0e544508240872b12f456d4241801202ec004861902720d345ef8bab2a2108960048241044a0e541cc8121072b0f6437d83710e4212dc8439191069623445b28813208e0e541728bfe8df70dd43ab916d01b2046c37d4757a1fe2b621ecc0bb096e1c84aa18a18844b090400483d9044a457c46f8c8d0eae28721ecc009048208948af83d887ef13fc37990d487b343fc1fb4225824230048c883d9119208945b2471786ea514a331c2e5287909060048717048212dc3b4865d22da046c0c19037298e198a3b4c65d15ca45b408d8b9509f2531c5f44241a3ae090238bc71722be1c5c3b4877d0de6551c259811b207218ea3bec71722be1c5c3b48ae52a22202c3bdd03725891da63b4915f071606f438190c3070e31743bd836d0de63b2472d84b317ad1dee3818c5d070e430c1c581bd06da1bcc7648e5b2a9a523450d4769a186457c3b444bd86da1c7c25e4769871606f43b48703070e31740ae877b181627c45fb836d120211d4005800d1316396a3bdc70318ba0e1c1c581bd0ed20db43798ec91cb61dec4f5954715e2013c480477b88ea1864568476994fa1da48618a7a8ed318648af8a188e2f0024120800902421da400480bb02a2430c1b6800918021c7c5ff84bd85ca511c25e83950192202440587fb206e41fc23281830e6e0c34a8e86330e2d1da6004839300123004004861921862ffa1e2c3c509710e668b6811b06ea1c84a4140d9896e402c1d8916d02361bac29b84ff0e4224741ba947723220e6446488d1236644844098ae106b251d418480d9155d1d5e1ba871b29be420c84b945f119241f40c18185224241fc868803306b652cc12c87a687ef0dd457190e707ee0e6238ec3750df70d34a3b43f78de60e2c80b86f723aa232481b83f68d4b0dd41a69553218a3002341c80b2a21198e432863a88c311840ae42c58392072c162465d89fe1bac8b1463f922a21aa31dc86b0ffa13d4566461980120d344e546138c3e19621c9c12115b109060908c0282330edc20c843a80df322c1934009801249ec120861302320024037838b07120db41c9863f0c762e8c376864d22e218648c6463f8726046430980090c76411c5d1463b9682184a1c9c11900de0db41c583890482184c004839317461bb43269171231a411c30ccc5b02b61c042fd861887270464309872f0c760e2c08c81b90482184c28680090c0a425c1c98de28c770f64641461380de002408c82410716184c376864d22e246348238c5b02b61c042fd838906da186629c8b790c9647bc00f8011038e072c0698c248c27002493d806f0232184c1b690ad06da303c32987c120fe448481b838b20561c74535834b06d2) (ReplayFast.packedGroup 6 0x519a2b6c2651eb500062b6888b111e3f3c3e781bf1a8e3b4c000934a93ab0ecc652492b8b3e3eec6c0485f820603dc6d8481985620e9240ac5c110be4d7a3ebceb103fe1f523b9c92b1e7512f625e82a913a912f640a8eb1097a34ec1548edb0b7e0a041198fbd1ea250a47b182a91db60a8c77c8d9d055a36e47da87d710323fa43b983191bb912f640a8eb105523b6c4f58f59097a3cea4f5c42d110f1dc47a844bd80ae12f41f988870f0a1b7c1988ddd06323cb240ac2a91db608041548edb0b7e0a8c77c825f0c223fe440a469b8b2608643e887d3103e224c95b86371ea21a6c4f3c42d1eb127961f3881b0f06306c71b8f51080a3d62495c2ab12c5165e2de8d3b086610dc7ac8f512a0e1a542cb8e7d256d1dae0e183ad10321dac7f4810f12563d8a4f1c5a5007a07fc02b83ef29ce4d2a4f0d3791a75277602a80f901c1276e7a884371b252766539884293ab26d476d49cf9ebe3d847ae93771db6273c02c894e939f1a3cac148e98b3e18344e78f5111d210b43488f58939f00f49b549cd84423cea4e5c8db11d310b415088e91eb1236e69d88db1ea12716119826b108626d61058f3a9317082479d496f854e36e43f187e50f9e36044b6c2151e7525a605e941c92cf4c248078c7092c70cd47a4495785763be24a7cd9d1b712526079932080f33d7c7ae8079129e164c78c869d12923b6c10385bf07f23be41c6c27505720e324a4c06304524e1a03ccf5f1eba3c647b089491db6253c10385bd0b261a7431d8079111d25260218f5f1e32018c114809f07ce25244a7c2551b92068a4a4c373128f087479d494580be027a49bc81b1fd122562058894925f080c79d43f98c224aa4a8a42eb8d3e03ec7e582eb1fb24c7a1e0c1fb04ca167ca90888b111e3f3c3e7934b0002351a1a2cfb91c450ce6758803d1ebe3c64132859f1996333c2ee88df1db607ec6a38d9707821f2c3e984f11f9e224ca918f61068a3be402d83391e750d1623480731996333c15d8db9269a016c2e183f91046212c1a2892d85723d2246fc0630462237a2d0c103086e385c7a881f907de16847ae86a12ae5168601881f904563cec76d805701121e0440c83bd0b423d8c198892b86363cb2494d51b2839248e15f8aec923f02243bf87811f9e20641de856103dd24669a6880e922b548c31d859d0b363d747a88f6300a210143798fc891b7541c95b948911b50e3678c838d074a041a481c21b1e750cee19a82c31e910ce6308859d0f961f4c28c889326ea18e419d833901621c7c42948fd885a3d442ce95231116223c7e785191036519c95b8edb1eba08ac9cc82751df2388c63b8db8912b1ac444a48f78d4231ea478c5990b7e39bc43f88811f9e1f340f780011ee5000e9aa80031ee523a619e8db891cf34ec7a895070062165c72a92c726a5237e01f938491b71a3c9a8485990b218da468c2a91ec123162d982832791227e31d8f60912b172411b90e490b3184477c483d856636e240ac2af1b71204e05480a7190a36e2408c2a71db5203e15d8db88b8b21b469d405b8b8a016c0f7480d854236e2405c20304363b6c9bb8d3a8cc7202c3318bcb05c62d4a405ca7b139a2962404c255060d2006a838f5c8fff051c57a47df837e3ac23eac2a91db50dbe3ea837d06de2f4a3eacb1506e22cea3e3c69d0b26560a3d5cd431aae12ac6ad47a9819623a23d3c5750b0619623d2d3d307860edc5da847b0a291a8e626945c8a2b01fc27c8f7f21e21a8a08cc4971c52046428a4797a3220dec4b4478da3220dec1e8466fa3220dec337477d9b063a6412e8ee8898b395c2628dea8ef300fc90180d28ed3081473f47579d5e364412e8ef68eab0374084894d0f2d1d166518a7c8e5b0dfc7c4471d9682055a38bd21329e1132e396866503163834265883b119a487a386c07f00fa2d3237dc1830ddf046c09190d706c91a9606289e08d4748145a1468388da143a33bc481239905e60a581792a6d19ce1c882ca8cdf17cc46446619b3a02cc94c823a8ca71c6ca484649857e08f231fcc9f087517fe37885fe8c77164c60e461984be472a271c31d1b41134e34a8f84897b0834a7c415b8766056a10cc02f043112460188e2688b319cc337867702ba163a1e4c6eb14e90e661f39422872b5414a5d439389c629e21c7c7032a610dd62cc933886e716f460c436d88de19221a6c7d5064212ca19ec44b1ad10b9634e8f5c85b70e1c06c42d380fe11bc0864295a32241f4a78424182620f220e9c07f1151071622c84ea82b715dc2c484d282770ecc1da8ca481b324dc88f400981b249ec06c8009027614bc899413b8012036409d838b0366413a004c0d902b604ec00480bb038a074c8f684690a0a4bc45f8956904462e6a0e9c8e70175071605d8b2d05ca074c0e28b3083a725144a3831282b7036409d800902b60904a6e829503a6301214ad4dd1682074c603424182b602ec0ea86d30ca61f0483f94dd05ca42d4602415b965a2cbc0ad8b3129be074e17280ba82b71d445968947017619840ea82e506d61b4ca2340d98276074c06c815b096e0e2c0db838b23362e720adc1d301b204ec004838b0c9a411c0ad812116562d941b982d281b304ec0e9800901b20a5412082db206645b216dd16d023612dc1cc863f15310a5638190170483048406cc241052a0b6c25b833d1c22)) (q (ReplayFast.packedGroup 6 0xcec7b043c1885a3d4478c80091ebe00b40fc8eb104ca06fc08387cd05261fb415d8db906730b9c07b83391a7500067af8edb1e321cc46dc800903f23ac4132810705260aec7b080010782279a398c00903f21cc475882371a763cec4c880f71df20bbc3f7876f28ce3d8419a892c8e63002413282e90fde1fb43b7884f263e4d3236dc47714b1033647587d10f1e09a401780cc85d700b476d8773046a3ac411c8d3b005e3d7c2cf81f91b720bac77c82a326d63d82175c25f05d518e66da825b1b51179e7f594668ad321cc7f944a7816e09d494c437390be3c42066c0a701e2033218dc7910efd0bae43987cb1b01023e6a980f11b3d00e60048a5a805b00e47af8edb1e3200b47ae869d040e0bac04780430636210c2538d93052e25246dc82bb128a3d841f38372894f3d741758079011d0c6e01c8edb005a3d741758f191ebe023c13380791b25023e78c82071ebe1a740048eb104ca210c14d88f105d20f9c3f7808f0ede0d5c6dc42eb9e3234ec10380570f8e3d7a016c0391db60bac78c8f5f110224bc0168d3b06360ef434f86931eb222547b043bd9e3200245aa8b6b05d24ffc3f78f3b16e61fdc8ce8352863700b469d8f5f1e32220449788431d620a6c18d8f59085a0ce47a8431b910228fc1f384071b2e3d42016c2eb1e3224bc7af88810012179c0168f590b8a3d8453683e7080a3d4418d8d9301fa27dc98d8c1a863700b47ac8009110224bc2e28f6114da10147a880310b3a0f9c02b88431996333c13a831b1df23d8c30883bd102e207440f88211f9e146445788910f0e545402d93750c72022c2b485c3027202c439886db094e214a046c0f7266900b602b892f1102002434f810316d6222c1788f610fde29b43c189e507ce0224046802d1c1221aa2f3cf5f1e322204497884300123ac41498d810f961f347e787ed28ce3d8415d93591b711716349888a85d73c647af868d05d63d7435f85bf0b26081c95885e71b7221fc7e785190b8a271415d80791df229246c942eb9e323d7c0048603110224bc42188dd1a7624dc3588f5914e60a5c175880e94e73d6478c8f5f147f023c1758db891bb180c49788810d1a222c7b086b11eb2040c17887ef0f9e206c6c084911d623d447e086f321ae0c6446e406180c2325a4e2cf19040e3d7c0048eb104ca210c14982bb1b7226d67e6835686370c6c46e49379ebe3c6444088430d1a00243608f61081654d46dc8945011e010c14d488184aa099c1328d9327323ac2438cfcd10d9216612a80d289bf29740408bb48073216426f80391b263b6c7af82d1136a28fc12a826b14e63be430882f51a7600245aa8b53146e212423e886f1eb21e7453c810b10e23d7242cc68d09be002401c8d931db63d7c5518eb1126e2a447ae85bf0b26179c440884f10b228dc18189d890b3164c06589c510b12a8e346800904d229444218f5d06061aec3018b53146e3d6423c8b4c94e70bd45394a3f90863ef40658a3d0c6a263c89c8a3e94e700241838a3704aa09ac06380f11df236e471d82af1ec127de02b89f6936b3b6c26f80391b263d7c758826910860a6447587cb1f9e0a844da80591b7126d6151934b1ec124de3468d931db63d7c69d802b126e3d742c989b50606210c7de80cb2a0e31f24dac009146e032c17b8842926f364c35d893700a210fa49bc0090d7616b47ac81e901fe0c0c51b44df80723b6c4da8a731ebe364c4c58d3b05a23cec4ec820b04aa09ac7ae8ef90b5a02a426f8e59126e0cd41cf493799a233340de816702d6457c9ba8ddd0e164c543f28f63126e3d421a8c351049526d676d898b1a7629cc76d8a91136a3d72548c2f7271d29e602188950816124c04f8945281127669e4938f0b6e1c3a4e7cd091aa603fc729474f8a361d3a280c7030a0248ca4c7c51b221523a628e905084df06e40ffc147035100e601c8f5f05463d8476d80b704de3e9494c803f05423ac469d8db903fe23a246dc00916a91af60048bca80731af47af8ef900720bd44ec8edb1ebe386c0248fbd1eba07a47a885930ee212f42b88d3b136a273a01ccedb018a0b44183825505023ac4539800916aa2d4c51b847d25ee263c43980390f96351a156d241055a40920d2c1bd03491af635e8edb05463d847af80b704de4a640698eb1009600fc2cf8f511a7607fc46d8f5d0d76278c7ac46bd94f23b6c1408fbd1ea2386c7ae8f5f253212f43b886bd1a761234a934a7994f20c0c4eccf5f1df23ac412f89d894f30bdc7af8ef91d62002412f810694eb0aa4152953294db16b47ee49d58b120ed41c889d4947328e467e8ec6947329b40ff8a391d3129b668a81fd1a55290690e94e8840329041008f3703fa3aaa535ca6b1e9a0fcc6984a6b87da0fbc69a4a659a2a34dc12f8d1c840308045204a3b94763d5244bc783112d080610582011d3129462df85990bce4b449934a4f9b46097c6d44a419dae39e410b8ec694773bc412f8ea894430ae406c4a0d845227fa42fc0f91b5505ae0b5816509d51b8e37190148203217c0804a09a73207a4378870e940f1524aaf4a03a3b606a24ffd3a10749217e08180fd1b1503be42f8d3301f633d2035c04900a2110a033c0ef00ce01aa4fbc02b01111ffe0d687fe800f001c619410199e2040469f49ed81ee03f46a049eb813e028428691c480cf019c077488b9f9a) (ReplayFast.packedGroup 6 0x477c861100061a3402c805b1e32068c34f869d0d263d647ae8f61112a08ac53682c11a760f9c2028db900aa3d440568e23011a03dc2ce80310fca1f9c10d881b0f061e4c60d83bf010e318406f405b80b2000c77c8f5f0002234434686110d1e1a447ae8f590b9e0a9c70d8b031b72364c1f38405015a09847a8824b1faa306a02cc0031df200247af80011d62097c02c8f1905261a4c0fb810680b3000402c8f5f045e3d74001868f11a1016677c8f5f1d62097c02c80c30002234402c8ef91ebe3ac402d800080b3002477c8f5f1d62097c08382990002234477c8f5f1d62097c00180010d1e1a447ae8f5911be25bc69d40038002016403c81f90006089c1148d3b074a0cec15e8db8800701e40fc80591ebe3be4308800900023ac412f859f019a3c6400181f783823d82001c2e90fde1fac3e785190005070615f83a482ab1fbc3e792ae819b07e4116892b1a7501e677c80091ebe00040aa8f19034603341608db91c4601e428c8f5d0fd6251c17440cd82aa3d7c78c81a300123d8403c8f5d0b2603340b1c2e90fda213ca9140cd928e3c6203cc00102aa3c640d180790b9e0ef44058f3a80f305540d18f19019a016477c80091ebe00040b1829703820b046dc8e230a321fac17680fb01ee3d6469d86b100f1070614b8f190d7e1b0446f8f3b074a34ec15e821b067636e20b1cf191ebe18447de8f510b3a058c16083451b71058e7de8f511ebe1afc9cc816282ab3d7c77c8059019a055406182f51e763ef47a881c11eba08844ec8d3a8383386c0b1c8891b2505567af8ef904aa09846c980f580922822066cf5f1df20004758825f019a3c64149884301df084410980ee819b3be47588059000223447af825f0002016c061c2f51085016e79d825f042a0a941538d3b074e36e403192ff0fc637749bd87e480b3000402d81f900b2089c1158229034634ec19d8db905823d7c7ae85931e3207e40048f610b7a030c174405b9df200247af800100b2016c78c81a3020e0a5c06682c11b72388c28c87eb05da03dc07d8d3b1eb2225403c40cd8012016402d81a3020e0a5c79d80091e3200040668b55043a086c077c9e11eb903367b08f191ebe000435f86c111be23f469d405b80020aa400082a71b723d8402c8ef900123d7c02d808f1b2609849ad87e914b6224c07880f50c7634ec7ac8a791eb9023e70d94170e1d016e0008ef900123d7c17b810704c2364c9ca80050ae207da02ccf5f1df200240008eb104be041c14982a900123be47af8eb104be041c1498f611ebe097c2cf8f5f0c2200041538db91f721f8a029c03100563622016c0ef06e63482005c08f1a110016005801501a5000601681f91ebe3b6c004800100a63c6400281631b26099c02c8f5d0d3a26d406640599ebe3c646c980cd04ce07040048ccb199e07e402c80f3014e3fdc3f787eb0f9e1dbc3c1879111d64d3402d80df1d6215ac2e18141046e34ec79d802b1c5a0cc43b3815502a61dd441741639db6058c253823c82c702dc78c8f5f03f2058c349869f1ec23d6431382bb1b720a041c68f19085a3d440048eb1037e1f343f683388503095412941639e321cc4066cb851b7100160298f1900123d7c01681f91df2068c30880051b2602a499586192646146475880fd0fd634ec174823705c9001602981a31df23c6476d8f5f005a07e40028f5d0b7e164c34e83f8800b014c00282931db63c640d1800100123d7c01681f9046e34ec1d2833b0b8a36e41618f60800b014c0d18f1900123b6c7af802d03f200147ae869d02c626d44a78d3a800b014c0d18ef91e323b6c7af802d000a1a7c7ac842d1ea203343308db8819b068c77c81f9067621cc69d87cb046e1f7a002c611001207e417487ef0fd61fb43b78519109e092c002931f03dd014e00082f90059000676d8f5f00023d740668f190d3a0a046c98267129236e479d8e5900a6258a140c0011eba033476d802d03f20a042538f5f1e321a742c985bf1df2068c1fc42818002033411e802c82c73d7c78c869d0012068c43840cd9ebe00047ae8edb0b7e002401681f902c6364c06682331d6209a447581070f960a647e782810d1e24647b0428184d22942066c1631b2600040048f5f005a34ec06682eb06020a0477c43019eba3d7c34782a31ec10bae00482eb1df209ac08380cb05f600e2175c00905030984a1a40cd82c6364c0008f5d00123d7c01681f91d6209a447581070fa60a6444980cd1b720aec44f4163800200247af802d02c608cc01f8fa51d623be412f943482c73d742c98edb03f20bac1408049249636e419e83010b7e058c2f48ef910fe0a8c7e7934f1ec10cf669d950707e6279a175cf5d1db63ac417583018d1e12f47b042eb85d60c0477c82a31ec2183440681f9067a35a41ba8f590d37111c1e0c3e709250c0669d825f0c221a6a175c593001207e4180810704be12f477c8f610c1a272a000c0091ebe00b40fc82eb1e3200043498f610782364c133810705360a5c11b82bb1a7636e44f6802b0f0f0b9c3f6878b1d3d0f067af82eb1e32000434f8f590d263d8401686070c0a07e41e082371a76129c19d92871b710cee78c80091ebe3be40d18611011900061758f19005a00247af80011b26099c08381db0535000678c8edb1ebe07e439880011b7208dc79d8d3b094e3c6400481a31116))) (q (q (ReplayFast.packedGroup 6 0x2402a80a7089603843c887eb05da040462c42c382c600c478c80cd1a7600041618db9047e0b047b0868d0f5e1b0c1598f1900023be4992838c8587058c018868d1e3234ec00480f705863d8417787ef0fd61e0c3c882f11eba533447342f180aa000435a8f5908960d5c07083ef014e276a161c0f700aa1a3400480010d5a1aac7ac8f5d07e60d5c3c287f105dd08fe07e8103040b364c2198f5882c7033411f81f900623c640668d3b000236e407b81631eba08147b086c304eb10ac4734219870206d2102cdb91e3203dc10c816383f2000435582051ec100c678c80cd1a7600040188f5d043e0bc40b182c11ec21a5c1ba8a3c838304dc27b91e482c70bc478c8d3b00623d7410f80cd1b7203dc0b18f610d2e28f20b1cf1901ee015410f80090baa0ad415f8ef9015a070478c8009000216cc70b82751b26058c22382c285e3033411f8f191a7600c47ae821f001236e407b82f11ec216f434b88e705de1fbc3f5888310b612f47ac83f3089619b49a944bd88560002178cf191a7636e407b803104320332161cc731fed0af678c800900023be405680e10f221fac173843318b1086678c8f5d043e002415a8a0d038331c47588fd1043100c678c8d3b1206033478c8d3b038200c47ac8103057a08fc06642bd9e323d847ac86990002169c2e78db9089608145b08f930c1100c60188db9047f0af41d2403183823d8400085a70b9e3c6400480f7040a182401887850fe20bc4173420584560e941588f1900123be46389348819b08fc17e823f0d1a3b6c69d800900023c6410282c31eba03347b094671f9e1fac177837581fa1642066cedb1a7608fc78c82c31eba16fc102868d00ae002400086ad1eb2040c63d8db9019a07ba161c2050012000435586b51ec20ef47ac423f9db634ec000823f05860dd47ae820d097a3d842b48db905423be42b585918b2e364a2b5c20d1026304c71d8eb104aa3ef44434569841a015c9a783bf0fb63d643c280f907e60d5a25ec2af1a76083402b8db908c23d6407c83f32af60d5a230c0010866364c69d80f1041a00042ec83f98856541a1bac2c31db61dcc161823f1db634ec6dc83751ec20fe47ac898b089603e402b800126be1f6c3c2879306ae03841f7881313b50fe64c583bf800210cc6c980f11026015c9af87db0f0a1e4ca7d869b01c10dd600082c3047e1ddc7ca85c90c361a2c17a93d90bd90b0e11f8edb1a7600240008f19040a0b0c7b085c128ce0ef43ee8f5910ba0efc7ae869711160dd42c885b12a0e4d4a1dfcf19040a015c00480010b4e0efc1bac00105e310cc0b1c16300010b0e76d823f058634ec78c820500ae002400083751eba16fc06683f91eb2040c35083f305e24cec1ab43f9840a015c0048001077f07bc07e838d8866364a0f7cff503dd033615d8c71019a31621bacf19040a015c0048001071a1ddc7ac83e702060e9c73a8357800238dc0448d93005e385c75842c39a763c641028009000236e407b83571eba169c1618f6128ce0ef47e78f590fd60b9c219816398f2058c98443579e3234ec07b8205001200041ab88f70fb63f3c7ac87850fd60b9c21982551a76364c98494fb1f7a541a161c0010c361ddc2e48f9506e908fe17c823e84a70fcc02b800110da1dc43ed8f510f0a10dc71b8d92847f094c0fc8d3b1db6002478c823f1eb20ef41618f60877b040c13443a79e32000415d8c710b423162161c2c3074908fe0008f1904a607e476d8d3b00120e9c7ae823f019a364c07e83bd1ec2519c34b8fea877b3c646c980fd00120aec4368c791fe90e9e78c8001071a3d84a338fcf0fd6002478c81f9000210cc6c980fd05ce2e1462c438d8c36116c2e48375a7fe1a2a129c2f904a50cf6215888684d31a642f3403187ce101472a80311ea1094e6dc8d3b1e3203dc0fc8edb000208eca8282430bee094c164826906e5094e310827704a6008419e8e2086e7002477c8c590ad108865358220842b08546784345aa72298a0e4c5d503921a24491422d8b6608b42c7433d80f24104610433b8d120b0c5764339a63a4ada180c68902ba072c51042eba9b20d92174cc4d02f90b969fd90ba84eb186c0e385b315d909a61d282c30c3627fc11d9505051a17b403c8433040648f2116d0411a9108867a98d3307e23d2a10acd1d04ba3452109c0091349052e0a5950c84070ecc1da846083ef00548e8416384ee24a2080c2770b4e181449440f38dca416a077c6050c06027a003c007192903361218e168187080c1038f36811b04046908d7901fe3c42043cc93182e30ca03cc6e11a9101b67558d8d04ba3bca02dd57f1aa5000e82091fc8003000400182b50002000c14e881900b60004036822b1eba3d7c001829d0d7e3c6434e883d001226c41158f5d1ec208a40fc829d1e32072447385b905624b947a4837b17a501b6001800105620004001805b053a0e9415a808704ea364c12a80091ebe0a7478c8f610d2601e4159824f1b7203cc17687ed109e01b431d8f5c80db00244d88cd1199a07242e785ad0c121424877806c810f0a7478c887d00f33d7c14e8f191ec21a4c00486bf0d820acc4408db9020e09d46c980f305da1fb4427891480b73ac47af805b0006000403c8f1904ca167c15a8f610d2600240b140799d6203bc78c405b80060a74000405984d2364a001c0091ebe) (ReplayFast.packedGroup 6 0x49ec4508a5d17a22efc5ea8bb50cca0f3c27c807f047e2f1caa386f30236405c38787a50dee177409c8839089e133211fc00914ba2ed4116c07f0272038a10fc0cb05ba18d46bf843318890846004836728d6041c08d82dd07b108362aa920880cb01947d3420591821e6c08642038e420d6a0f7c4f3024635440bf41d7a596075a0e4c11b024638045e441bf89e6048c0ac40d78196035a0dbc43b051e10f20ccc0091621058e0048a2482ab0024586414d8012294a08cd3d3076e0d340a68bb7030611ec08c414d894a053423d804d176905369e983b7094a05343d28408829b060c02681198a2a1eda080c717222602ea071c4f302462932070c507246d037e790865281072ba40418a94819b0b740658dc30d463532056cb8b23e6184a053c37f162d02361a68ab681134b340a6408394361ea45584055826e5192029c46d0105013614a8bae8007000c824402b8f6e1ef483688c311720462001c7b70f7a41b408c40018062000c026830700a63d84001800100560a8477c8d3b05120a0c6c98eb118262042029c003055e00ae00180311a7600246dc802b1eb2014c7ae83f300aa3d842258695011901561548edb041a094a029c02b1eb234ec6dc80530062002402a8f610896296452a8f932941015669d80031b72014c02680310012000402a85c90eee186c2f69481055a1a2a015cd3b000600042198d93005636e4029804d006202247b0830704aa09c477c87e30f123a7a044c04d000600c469d800900020c1c02aca3705061f5a026cd3b000601340298db90062002400080551eb2538407f8e591b2606f40dc8199051202cc90b8f9e80ab000401880090866364c065943480a70404000404d8006013415380030062002476d80531eb201547b080891d6208d47ae869514b5022669d81f91db601547b0935f0fb61e140298f5900ae00c4004802f01121b6c52d4055809a0abc00140539a76015c0018001009a0a8477c8031001210cc6c98a5b00a63d741fc8c1480a700240188a59000210cc6c981f905a234ec31785dd046a21a47588a5304ba10149c58f50809b000c0188d3b001236e40268edb045e3d740298f6100aa3d6434a83f3089602365d98f9317790156001804d1db608bc7ae82271d6234ec01781f90119014e00187d5009b07e40268f5d1a76014c1298f5880a711846dc404d9a7636e402a81f9000600c411a8eb1005e014c7ac804d1ec2112c9a787db0f0a1e4c04280e302a239640c481b6809b36e400185eb00a63d6469d8003046a3ac4017800100aa07e4018804d1b2610dc7a883ef123d014e00182351d6200040fc80311a7610cc1df8d931ec217ac026c00904ba50d2001cd3b00023c6411f8f191a76240c0018031001228da001cf191a76000411f8003009a3d6478c8f5d0d4200c40048d3b07e629045d94003800607e4029822b05663ac478c8031001231c49348fd1000206fc21b8f5080a701347ac800303f23c640188d3b00123b6c1de8f61074e041c4ab80570012000417381ef0fde1fac2b085670f9e1464957932b1d620a346c9404d80063c640188009009a0b047b080531eba1a5c52d405380060134159804d045600040188009086649a2026cd3b00023b6c026833d1eb9013669d8edb00ae00041cb800303f23c640188009009a3d842e081ef04aa25a412a866118b1013630d85c908b61a2c470833a80073c640188d3b001236e407b80031eba01347ac86a114b501360018f5d1e3236e40fc8001009a09d47b0404d809a34ec6dc82b50baa000430d8f1901ee01540fc80530b660af422381c90d1501360018f5d1e3234ec6dc80f703f200240008edb11ee0cf47ac40039b7207e478c80311a7600240018f61009a08ac0538f590d32112ca4d8bbc814f00042198eb1005e3c6407b80091b264c243c3404d9e3236e47b080011a7603dc02a8031001233446668edb269e09a42e087db1f9e3d640f787850f261fac12a82ef009a188486785390866364c16680a71c5a0dac07080df20623e1c3328723179d000e69d8db903f2000c76d822b056a014e7588f1901ee002477c8c71266a0b9c2b1815480071724000861b0b4e3c6469d8db901ee01540fc80030406014c0e580ad0b1e01e42f640538b92000430d8f1900123be4029825518e217b40e3822c80a707bc2b3933480073c642e480010c36169c69d80f700aa07e4018800900a6072c05685ed0a72238c00140ad8012000412a827d04ee07bc1738d931d621584a5287ee80a73c640fc804d800210cc1b9403180620bf401880cd054e34ec0008db902020334018829d1df2013469d8053139a3d72029c1630062033469d80010b4e014c4b68eb080a70bd47bd404d9a76033401881631b7208147b0804d1eba01540298f5907e6134c44b835680a7058c0188d3b019a36e41028f61009a3d7400084331b2600ac046404d80aa00042d3901b07ce0a7477c80ad009a3d64225835706362772026c0ad07ce00042d38055086610146c98f5100a653ec3bf87810a321f8c12a825d1d621dac0f4804d1bb9081601882a90199058e17c8030820303e40788204811b34ec6dc8055000210ac7a89507067100c60668d3b0012000478c80310d1a058c1618211043e3ac47ae8e170d561ad46c98f611eb202340808db905663be462c861526de4c62080ce170d1a)) (q (ReplayFast.packedGroup 6 0x42d439b811b018a1b4c14542c38e060bcc0ed83610de6401c16142ed87221b4418a954685cf3df42f9886485871c7c161886310ca1fec81b907f030a060c22a8736858721ac3fe84f5156d0af61d78499027d0ad60048bcc855f1fec403841b02861f94125835d06b60cfc1eb883284e70b140f382730ce50a3e12a836880771c7c918837918921f04123803a851b125c4264289a92611c4955427d9c9a544c689821d1cd509d608d812f030641ac1b2426989fa0f1210fd43b292107aea69886a82ef444c1b2413f8e3e201a093c6bb0e1d040620c817680bb373c7318e70809b01346f0850725e20574004805d020223841898531009a378408085f902c6002402e92310f8240dc1bc854106d2297489982550e3e060c0c280bb03aa312409280a9092e1b4c30b835082030174004804d0a0e4bc40ae8de10202266c1898531009a00246f0850725e204042fc8b0f24621f0483f85ef206e15044508bad00ba2efc899871f030a2ee40ea80c5092e13c4369884d095a433439c4101827e0174004804d0a0e4bc4298855908d21f849978de1114207ac3aa8107043e04040ea831f0e06154439587290a4613243d9815d0a0e05442a18127003216041f288b102d60bcc1ca4127892a177438c85230eaa03742a193af21ba0dac2e69563031e04d489087c514560d641ad94211076197c8fc83af083a06140c1824b0192043c3f287a30eda049c03b84f11b99087e02e804d0a0e0024978815d1bc222844ca831303d60024450804d1bc2017492c8bb483d70174004804d0a0e4bc40ae85310bf2378449d8313001214c402685f91bc2141c978855908d2017409f88a102aa24ec49c893d0a7a05742a18b1706d21c7c080913304aa17740cc849503aa125c27886d30dca41541c881250eba298c2dd85f70b9a2bbc09a808105c641e48b984cd0772208c412882d0df2201c81b879d0836061408581d110ad04fe02e8009009a141c978815d0a62156423487e10bf237844508b15135a2ecc5de813f0e061324394872b1046040489985dd247a2f142448b54827f002458a8bb3177a1c0c2a8405d8012013428392f10fc214c42fc8de100ba058c01c8a5503b2297a02ec0090a62013428392f10bf2378402e8b0f16ee2f0202ec8a1009a378429885f90a0e1f84978855908d204fc00481eb0eaa041c1b3875501ba0024899937d16fa558c0c787b322421f0c3e2883b043e0f3caae91f904d2197c3328513075e10740c1818508ca26dc5e4835b0066043c0a084f104961d043f283430eda01dc02e41eb809a378429885f90012228428387e125e21564234813f1632199439081eb06f61bf43ad88c9044640dca24810683d72c640aa8b1722661e340cc413f80122f4c58a89ab135e2ecc5de836f079e037439093c516fa558c3e187c50f2a1ecc890883b04060d64aae91f9048e196c333841d2892060c0c2824b0066043c3f2876d00ee04fc02e810b03d60b441c482c684d34f345ea423f89e202046e6421f976e132c5da41ef80122efa0e9c00917a107260048b1682031c0c2828714810742fc1b6404d8a622284282927b0ab24bc42ae815d009a06bc1d08363073a246c0808083142a282c50e8a1f1436199438d88508107057448d8083039211a41b081d303de2b5c3aa8ab483df087c2658aaa83a72bac3638ad483932a5c10f83611511020e0ae891b06c2020a080c5310a0a1574026839d24f62284978815d0742246c0e988a124f614c4282855d035e0d8c08092f1039208fc1bc94d903dd08fe5198a29045a28c20e4ca83039228ba0f7c2d906c904065338a690202289a0e9c5310a0a1574026839d24f62284978815d0742246c0f781d2845b1c6c34141ef80fe13e409c80e3149a0d9437986ee83a714c4282855d06c60e840d7855925e249ec45081d306c211a40f78137042208b45ec8b4117b508b606e818b1f660422108c71d171d07be57f821f1641074e58f8bed039304641bf86ef1131046636990570de60d92026c5310a0a15740d9804d00120464487850525e205742d4414d8cd6263a08cd0190232489c05d4119a032228408c807f0a0a4bc40ae813901c60e1c4cf93ae823314148b190190da6415c5d7404d8a0a4bc493d804d0e5e088c22881190012284455c8abf158619941bd87210dfa1d6c4a688c88233013429885050ab211a497888a1001208b40e4814d14aa297c53884f90cca0f3c390837b02310726004872f0446114429885050ab211a445082dd019607bc5db81c903a507be45085310a0a1564234872f0446114409c80cb05ba002497886fd047e01fc108810d03de2ee43ca86650e420dec6f9423f8dfa00245d686650e420dec3ad88c9206e41240bf9147175d08b628292f124f6228401c826904f9046609c86fd0eb6232c46688331076113a026d27b114201340048ac114222adc55f8ac3052a1e3455d404d8a6214142ac846925e249ec4508009047e01340a68a5514be15fc01c404d801222840268bb7039213e403f8274809b228428292f10a621564234822d04fa002438d804d0232143c5dc41198012551c379811b023109f6004927b11422f145d9954709f201fc08d827582722932116c009252a08b45db4269824613cc24b800917a62ecc5de82538a7e01fc1e781390dfa484211fc0090a6214142ac846925e2) (q (ReplayFast.packedGroup 6 0x2f0c24b84a901e7092c3f288750dfe050a052c0ad014a071c4d9810b1275029601180ad22be02945e881c914ba05041bc847d01e5029601180ad06d2029402681b90f92457c381850d03fa1c4c36986e50de20c8418b831f0722310ca76819904da0a1c15282a71b9637b470a8e5d2a5a38e20fec04d03721f249da8321063e05b46fb8e4d26f207f4705423189de4d920ccc36b0eca1c647c684ef06f206620e8c6f119ed06de8af8bc6814b029402680ad0635042e1bc810a81e707249798bc6814b02b438180230a1a17fc0fc8547009a0da40ed82f3275206e4a50915f252251440db80f304621c4c19090a903a20292118d4a103a208c2079c70301e60e42118c5f705e614340fc80a51f1602441188027049a0b24073849307ca318c27540a584aa05442738149004e029412693e5092639947238e1926aa3f0c1a941d1933226c4471893f09ea1fca0dbc9b31276267c0a6c37905cd042e4aa923081c7143438986d3117902b6026802309ca0e1c0a3870306d2143407180ad134a2f2c5dd8a590cc611d40a6810b050a0a1c3a788e92a7a1d920a6c4e5070e375c381850d028e0134249814d0e260c8418b923b23922bcc04b9566829b1c0c2a383ff071e17f4250839082173c1478d8335115502b6071802309ca0e1c0a3870322be02b41b4850d0a8e3df4432886f206e1e740a68b5717a2297423e82e30306046c91d8073021603540d4851d0a4a14a429584eb0eca174c20083fd036d053638f84ef0a76125c12a8dd70e0614340a38f7d117a218c432886f0da61fec40382bd206e41fc3ce8713030a060c39b83e9018a02ac08d81250c5e48ec0399379029a0b44136827f065639cc184835d26ea250c3f387a103a211cc085414d86720e1c9ee91c921b60cac0f287d904e5038e01184e5070e375c0a3870322be02b424b83690a1a151c02681db05e617fc04a80e3179a26945e58bbb14b21c7c29e93a91762124c1e584f1029a0314144862f0e6e22ec46088070f7610640c181b70236145c28d917d09d6105c3b2414d879e11d43818879030a1b4c3d987b70f721c4c41b8f7f114617742fb917321ba0532144c4932979038e0118dd7028e1c0c8af80ad09de143404a836905e613941c38547009a3df4432903701c626cc0c28183018a046c91d912922fa16d42499567087e128c8e486451b8a0c3caab40e390ca41fc38f88bd0e6e1b4c31780e2829b1d9432d91dc81c71c7c432903710c61fec0c28183018a046c61d40ad809a014e0908bc28047014ca67802280ab0de4624402381c6014c14580230e060e0c3af8729133a0d8480c836500aa0134056891d15c62b845508a9307220de431a82d72a723c741d08e5c815b40641b28361009a418c056927f166902b68b18509133a01343e480ad17ca0c545fa40ad8c6a0b5c4ce91630e1e14242f68a6d015a0e8453a8e4d1c0e07f46f840ad869e3c2202ac04d06662aba011c053070a54cc38192bf20320d941b0926300aa05340ae83a10dd202b4831802284d341c4a4940e380a640641b2870306c2498c071814d04ae2b5454b8ae706f2050423892f284af0e0c381926306ca13bc12b926f152a0a2454742578dd21b74544414d80a61c0c1c1875f0a56267433f868524c6057480c83610516013402a83a10dd202b44588a130926135c0d482c100460c7c85d8d991209038e0718052815b14ac291851b0e06151c2848d01015a071c0e5825681c7406482c836480470134381926309260e0c3af85270a3605744ce901906c21c3c0118cf70bda16ac21d4055870637d4430405385160534029804d16262af45a9834f00aa2f0c0268b1306f20b62029d0c3009a053455e828b16a60d3c09c89a500a629640de807d01c6469c5e1811b0de609a4480405397962af45a9834f02721c0c5d884f918ba014c5dd414d829a0cf4545814106f236f4856811b2a8e2aea0a6c351029a430c55f414d86a22b04145814d0e060d0c55d833f0a120d5c432907f05c242d21abc84914210cfe54e8ab708ee15342f1886510ce40dc83f8f7f216a317419f8ab886a30534381833706871bcc27f8712829b0cf41b4890f12261c0c026838702f2053219fc4ef21f62ada177cb570f7e046c177433d866e0cee435877b10c90ce60e681c7065505361c382db0ebe169c2d5852b02990bbe09182ee866f21ac4329037062741240904257a61a095a176c4690c5e540439c428b809a0a2c176831313e20bc2189c3130da6013485a88c1108e0cdc48e82f0866f406470f83648667013494642ed85160134176831b962601345e6836924620de44e142ed809a0a2c55e82ed0da61bcc82b8bc285db0a2c02682ed17861c0c8038bb1157a04e402680e300fe296218ac71f0246125c27c813928ca060c3d987fb223a0ccc19b835885db0134145870309fe17fc38989a9134a17dc86e804d0e0626941c382ed0ec90a2e145901906ca0c54369831b0672270492b8a968673406483a836486370a2c18a86d320320d9438192bf0636270449282f086371c64839431585160c4e80c802305e31c0c931838302ba321a177d547178d0a2e1458368858713fc8dd8af085170d841458ac110d6219481b90490306451c5e3428b85e6076c1b0871f05860bbc55d84ef05161ff2177c71f10d60a2e43188650ff640dc83f8183030a) (ReplayFast.packedGroup 6 0x457c195814d06c90bb61b0832b0cdd041617383a100760d841c580370dd20d8408242e7806e0bb417382fd06c20c52173c2ed007600dc0a3836105ce0c5c1958605034e0e6c63f42ed80760d8401182ed06362ad49428b0a8637464c8ce8a8885db1d0c01b41058de613fc912870f09c631fa01dc25500760da2080cbc926fa42b201dc31b0742040401d82550e3e00dc011915f06ca0cac082922500ce181436986e51b8e19d435f82ed0d8504160d5839d07421c7c02687c9067e091c19c807300aa041219cc71f00aa0ce219fc1ab068601cc19f81059466512406582d50f724efc3cc847308f20414594848716450d0e19c833f86f248c436c8802867328cc06593bf08f21054591433399564ddc63a432b863e0c74387902f271e48ea18dc03b006e0a3e12a828f05ce1814301938f2a4e057c17e826384aa38bca0e8262862f2e5c82982e700be04b4077427d87520dac13e4315809a0a3c1738605271e4de465587c885cf4cb42f2870e851f143491c939302d909860a38c2d242e05b201dc25506d206641308023051e013454c81b500750a3e173828e8603512447281190f6e11e4912870f21e2180c62f8b5e85cf098401180370332287c99f847312ee2b5a089d1911422233c4bb90c7157211cc089934126222aea16bc8bb148a2302130c37b2322232481b912120fe080c13094b2850b13dc9394101806e09548cb87fd1efa13b41b286f3244a138c3374037809a00dc08082b5009a00dc080828515c6008c607837b05ae2cd43908f8885af27d44f88c52850b013401b81010046303c37e828527ee2cd2142c037009a008c0808c0f06f60d840ab8721181646441c088c92242080c1ac824706120b5c1d0828514f90b5e1c092e68203008c026803702020b5c0048bce85af0404011804d006e30341b08ba505ae524a088c30b02210b8616e807f08f6035a16bc023009a00dc1b08ba511821eeca248a7e820300dc16b810116ee013416cc00916250b5e02682d7006e0404599804d06c22e842b78a7a85af040401b8361009a037c13fcb411609040601b804d02020b5c35e410182020b5c0a3803706d200248af804d178629641bd91910cde0f4418f831d04fe076c5d8870f2476198c203883e85af04040d58361028e00dc0269053172e04b418e838129fa30b46c280ed02ba24c42bc8587130619641bd8c24820300dc080804d00122af49618009009a40dc0c190490236551c5e14101809a00dc08083611742107c53d410186c200dc0268101155e0a1e08c86ef168d040601b871b009a194c46085e10f7628640c181190ddd00de0118101006e0a1c162c00917a90a1e080803703a6040401b800912fe29720b7d19d158104060b78287006e008c8af836509de04046088b3d06f20504459847d15090406143915f06ca13bc24b816f006e14ec1628b390e420df437e91570282214456787c1116611241e6884d08d204045fd42c586c2055c8c985df146105be01b836102ae008c0b78c110bbe2a120b7c287028e06ac01b836102ae0b144fe89fb070253f404480ed150204b40b78bd7267d0b160a381ab1c0a0d941b08157028e06ac2ef8381034e035422980ed14dd0a1e01b828715ce008c8ce8c1083fb07f40ab428ba3260a2454b4287806e008c1438aeb0513046427b92510df50a1e01b836102ae46740fe428585ba3c7a0fec5df1439043e0048abe811b023455d40378012043c0fe80370216464446790c7050a457c7be8364850b464c8ce8a9484e74644464907f29260dec38f84ef0dfa467c23e9193144500de01b91911192233c81b85ef20fe431ca59827320a6457c08d836509de4d042578469076e18bc0c380c5087d09ce8c888c920fe52cc890903706f60d848ce8203156209861308184806f09cc829915f02360d94277871f0a761bf48c8837b233e2324238907f296618c48c888c90bde12bc1d69121206e232c1bd86fd09621b5c36a84970e3e1e5c14681872842080c18580b1006e050c3cf427386c2087e8c888c920fe524c8c888cf218e46744248a0e83fb008c0fe821f16764a141bc8ae9215a457c1b2421f86c2087c8af836504d2495c585421f8e3e066454c821f156907f601181fd140228140cc8c5315d107f60fe826da2be24cc1b2424b82362aa20fec3610046066455a85df143d066627b886b117a219436990370df5043e011810f0332042c8c98b1483334df458c92851586457c8568bc8821f008c056810f014a464455f88cf22be431c7be8bc4821f02b4085d191119241fca59837b2242080c30888cf218e40dc3cb919d0e3e14ec87e8961030a060c7be84bb08e202a4019951d109a1e8c3cf40ad97a60cf4561915f028e297c5e4884908fa13bc4328867115a4efc45e90371efe18bc06286d303061c3c08d84ab0bba48ec039931507f610fc2058bb6814b46745e940678de24992011c009014a008c9da8317142e437c9e787030a1a151c9318383133a057467b875f0602007c2918067058a0e8497340a5804602945bd804d0a1a1c0c84e905b064202b4483801100262292056c703213a2dec28681471bae05cc45280190022027a052c04d014a2f3401180ad06d20134589837924621f048908465061a40dc0c1810f0e3e31240c280a9006641fc3e182550a822f2c4d189a7216a1cdc2cd863122be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba0c7c04d0881043625183c682132de48c341058e0a459206bc383275903360268f18815f03b40ae87d880ef000c0f2832d008e0a4201dc07700762ba45738a1b015e0954186407b80f6286a057c03b14362ac499f807b88f211cc56491b115a500ee01d80778702000c376918d1f220e9494b82f500f2260201dc00307020e9417a807708fa4cfc01d81fc80ef287410f8a1e80eb1c6c0018465204652cc1ad83090da618bc12385c68077087c55a40238da61bcc4e08364800700ec011836706c60134004810700062964a2487b31f6201dc5e7918500e901de01d800900460d8c0268367020e107c52c4075a4622c4a001c02300064624026803b00460d8c0048bcf0d7a0d9c083807514b251243d98fb1106e01dc58982851c1a063ca318bba80ef008c1b183670012041c01d804d28921ecc83e8721236222dc5dd4075809a00ec011836300122f3c390853f0d7a000c25b8bc3092e0d9c08389a3134e2ec452c82dd29c2512406b87b30f7201ec03b87fb20fa201c3cc8109015e1c841bd86fd06b2080c3ad830b049219949214003804603348cd8075019a123403a802306c600ec0268009179e1c8429f80cd157a14e4325834d00062f0a066c04d0076008c1b18009157a041458980cd06f2536480c8bc2820b008c8eb80cd80460d8c02681bd019901d6026802306c6002401d8bcf176214fc026802306c600ec0048abd04260b9c37686fd027204145e18959202e1c043828074820b13e482487b30f6e43c48368104819b00240118363007601345e786bd157a0d9c0838261069a2f0c824812320ae444c3db87b90da62c4c8368799236238a45dd83b714b2033406582dd08ea0c1ca57810c84c3008c00483630076013455e8a590012008c1b1804d00762ec435e836705c2041a01dc009007505fe25b8bc4807705fc011803b06c6086c5459193158640941b58df9023645b48568aba843721ac7cc8112807700ec0bfc023096e0d8c1b3810702423df44329037289205fc8c4802282ff008c1b1815989de02a452f4113830645bc189403b8076008c1b18367020e044c0ac886b10ca40dca2483130dea518452f4159822600ec0118363230a2b0a089d19d00461bb401d83630225046650885df021d041624b81231c52212c1f581588077008c1b191d7020a008c1b1919d0076043a082cac310d6219481b9049030645bc5e440698fb20c5201dc02306c600de8c888cf218e0d5a011c04d007601a415a803b009a008c0348c0f06c2055c53e8105006e06ac3d48b34806f04141ce804d006e00ec034836102ae29f417e8023181e2b8c1bd821b16da04649124105809a00dc01d806906c20bf40118c0f02ae27d44f8810515c605fc0dbcb77166905fe1c081470112404c0968261036d0416026803b00d20d840ab8a7d0196008c6078105166a444c91783650f8240dc8a3817e820b013401d806906c2055c53e80cb13ea27c40118c0f07020224006837b1aaa485c0af8dcb1a16054c72240698012008c034803b020a2cf45ea836102ae15bc542410580d200ec01182c5004600ec0348a8506c2055ca24903710ca21ec5f780370c06142484e83010e1e13a45758321035605c2034c00900760b0c01d826306c2055c08280370a1a457c1478365073a0b4c27785f105fa1c841be81410f52214462488b311f623e432d824708d20b1c165830500d10b4e51880cb277e11cc23c8b2727d22c82131c03b04c60b0e0b7810484c704144858036836f05b4021826282df02a427781b6820b002401d816f233a00ec1b08157020a2a5c3d48a1c820b00dc01d837b06c21bf43908927124a055c17e8381143a51243d990370ff641f443282030eb621ec123865b15960b2c163909d0c0603a4082848d0d8902a684d919080770024054804d004600ec1618b37179e0d845d2856f14fd0b0e0548023009a00ec5e780a90046013401d8361174a00dc53f82c301962b94a2481190f724894387879916de180c16a8be905a625dc5fc4315828e4a4431540a9806e00ec0548369009a0954346800914b20c361bd871b2322232481b912120fe061410190230e6e031c7db42ed85ee4cb42b2831485cf00244d440a985da02a2161c1ab028e0c5c95e4285a85a0dc4589421b869e0b547814105a44a4e0c38740a9820a086c1bd91910f2e23241869037224241fc0c28203204652cc05489d2843700ec0828037043601340049295157904165a08104843701341b08aaf149604648c88139244a1c3c46588430c0643c41a78b88820b00ec01b804d04aa0da40828a93145a06d408c92250e1e0e643018b1c820b013408292250e1e1d0c30183a1073a02841bd91910cde3d0478f8d3d11920c7410d90371542412486b8b64820b0c7c337410180122c62046c3cf058500ee004808d22be00ec1428023020a040458c403b801202341428105004600ec8af8bc88077008c0828285006e00ec064ca5f09de125c4db89bb0a761a344bb8bc108e6153c9df886310ca031c064813f206e106c0c1811f05cd0c5628685f10e1e532435f42e789de153c4338863092e1c7c29d88bd115a1b5c36a87530dfe0aba142c08d22be05366c38120811b0024011808d020a2b0c27b90591552451c5e4408d80120414142837b21fa13bc27a808c820b00ec011836105ce04140d582ed1616) (ReplayFast.packedGroup 6 0x2baa056c71f1552061485a873702361b4c10740a38de20a12046c08112d501a63fa83528047032401180a30a1601a40f58009011a267c30184ef01520eec4dc408d814601a48c780690046051c04680ad03d6008c00480c702de2f52063c02300d2028c301868d0a761c7c0ba81210236047c092849709de3df445e80e310c6219443386d30dae1b5437b87fb057a40dc83f828f2892061439b83e90612031c31b835d111e070c0a140ad80d207ac011800911c2042405d80ad293e1bcc0978a5f051e042e1848796821307ac00488e100d2008c27780a9015a297a051c1eb0046002405188e1132a13d443d88650bde071c0e6915f00de267a051c0a30193457c01140a3814601a44bb802300d2057445240ad91c62292051c00903d608c43fe8865206e218c83e81112892048403480230a1a042405180c917a9028e0f58009046202a2046d3db114901a60468068812f11cc5de408d8046457c05180ad0046051c91d809700e62bcc894824927b64624381915f0a1a07ac004812109de3df4437879d070e223404680d501ca128c503840301c6074c52e8b5708fa4582056c02322be028c01181470e06457c2868549247609242da80ad0de21b940f58009294208c42a78865206e152c0c280c5070e31741c887650926277a056d23b0a1a0a143898237021501a6011814d096e01a4051c11b02e902362a493eb015e559c0d48525014501a601186ed034212dc0568069000614340f581470a9248ec142828f292a04640468403271e05ac3a387010c860094188408d8dda0684389870106220094001800902423df4431886520fa40dc0889449020e079c04641a1839a071c1314175830641ac09040ad804607ac0a38549001252842a9886310ca41f481b80ad0dda04440c1933f0236041c14281db021504468c88a5e8217143491d8285051e010c04f80170622128438091c4815b008c056915f043501a6011850d03d6051c2a4800921524a440ba8041029a1bb40348f9d2a8a042c18381c7048202bc18a89bd12fe26c2034c50d028e05d485480412522457ca5082310a9e218c83e8111012246444dc89bd00d10446376850d028e05d4854804100061524085937104964c0c00c801b01d21c140d0902d0c860442125c0410a924dc44f5805f19390536011915f029a02b2120c50d028e05d485480412522238c4708068843707ac00494a1046220d2056c1eb001202b45ea41f5838e162c376830683d709b4011408987020222085c4a10e02042c4f541198e0a46b2088c3070b660c02085c50d0dca1c0470740df98e231bc984408da24a30e201bc0031cb100ce08f8110804700dc0118033011a000c37691d701be45b4435911910c9037e43588650bde40dc54f94ff1c5203141db8972811b00cc01b864d051100ce19e802300122b0401990c315860dec00480a905ae13bc27a90b515761b4c98840338012008c560871f1222243401b82550a762afc0858ac30e06317455c84710aa6218c43288670ff640dc83f8185030642d439b8033023618cc31895471576125c277828d023e1b5420e82af0dfe21d43f2937506b60d041ae4037811a430c01b408d867a00240118ac30012008c0468d871575023600480230de64c44aa384f5049500de12080090046041c01b80230012475c3818c5d01be02340fa8bd0811b21ac4338f7f0e06002417786f329c651f427b800903d62efc0468bb481bf008c0048118814b147487c40378012008c01b80a5021d00de01180df043600da06fc009020e000c2a5800105e2037c19b810e81bf002417780de85e31bcc15a870f271e0c1a06fcac101be2b0a177d059001207ac5e342418482086c144c02300122afc01bc0230012475c01b8ac28483008c004824105de2b02120c289000613dc3fe886520fe42d4369833709fe256412082f103d20c0438986cd26090bc627f800312b212cc120860903d215f498242898012008c08c81068047008c17e8381058507d638f886b10ca41fc39b903710c61fec27b8aa902363e34369928103ea083e5c0828e807700ec85a41f589ee1c7c45e886b15524a04369886310ca046c06580c7051e1fec83f83090e6e3edc1ae407b919240dc890907f00e900ee18b86d302360c241474023804600ec1c29025051227ec178802300760e14812828915022b9c5b88139069e2dfc7bb847317d646c45fd40238616008c144803b0006248403d871f0aa64cfc431886515621fec81b907f05ea060c0c2831b216a1cdc18b811b018a1b4c317830905360a5c86d91c903ca079c0fa80af0722083a011c2890076008c50d431b830a1c7c39b80c512bd0c5e0c2871f0e6e1a941ae42898512259401d428980760a2423e8003001240644be83650dd222d49a0428985120c2e01d8023870a000c381953300461d7c1d2902f0a5654f2144c03b0a960c2c144431382360a12185c38500061c0c80b92fb0ebe0b2c46a8d01014200c2144c03b070a409400180090e06405c4be83650dd209a450e403b851200ea174c0b505d10c1e0019304860b000c9f34301800625ea170c003283d0b4e0018c4a8597000c63342c780063e42161c003074903860d680e0856b1c04371428f80060ca2142c0030659098e001832684c3000c192415b8b1a056a124c00327f5087e0018cd083fb000c6a5406f8006)) (q (ReplayFast.packedGroup 6 0x7b68058009015a041a0efc18b22be06d40118ba50de613fc25c811b168d062e11d8009020e228493d8e0303da22fc234904f035e1c2422883b704823804379811b0e1e17740c581df15122c04583857f15fd062e397821103061ecc3db8fb11efe062c5558515148d062e1e783f5098213e40c58a0e848340640f6423b88a207b49e986d3276208c608d846a83db00240f6908a844b0d8c018421980060eaa0f6d4f5020d06766dc819d1e91069e0de81a683bf2c2c0d781de83d70d940efc009020d070e00489ac831b00244ad417585460a8409d40599ebe0164758416f8bc631043ac416b8cb6073a019c48f006501ee05489f880ef148c28f85cd224901be59f830680d307ac570406796ee303201dc39f1cb100ce03d82ff00764bec01989890c0a063493e815c806705ac01d807b05fe070c0d792fb0066141410d8003059608940ef930103d900ee019807b05fe0862019c07b03b601dc17f81f9071605449d4850d22be0d9401d849702ea2f9c53e89ef13e613c49e892fb00ce086c0d5836b02de15040a091b90f821f0c81b91210bde43dc0198ab300de0c241188c0f0e421bf4567884d06be0d1c1e980b100d108c64fa89f10e064ed486e855114c642ec33e8bf684334f4410c92fa82eb06c40e1407782ea01dc5c6816a80ef01ec0ba804d05fe4f441d281b1035e0b2c282821b044a4c0403b81ed83da228490541ed8dca14140ed804d0a860bfc9db823b0e160ac468281ec844b141410d806705fe01340ed8261060a0c3c012858f049e07b64a8829280ef076c6138077008207b20efd30100f6076c17f81df184e07b403b421b8bee52fa107c3b3076210320ccc09113ad05d603d819902e9077e03d81db050a098c089920b096638d20ccc38125f505d60018975015a01ec63581db02e9063638086051b8e15949eb86bf03be19220bac18d023605d20c6c44508d60c24369826282eb1c7c0ed8261050a0c2436990b510f222ec06287fb131a0b4a08ac285022a098a077c0ef09ce0f8c44640ef884a119c2948a0280f703bc0cc807b015a2db40d78af9041e2ddc5ba407b8436066407781af044a01340ba82f5074a0dac0c6807b15f5063609c818d1f6208c2112c20f043705d40a880ef033206d40f58965050e2dba0bac0ef033205d40d881af150e083c5a08aa4841f01344ba417581de066410780ef02e9083e0d581eb154103be00180ee81d72b840d58b3281cf039c075912a82ef1c5c0bb40ef87b603ba0dbc6f3202e1c3c3828dbe81df03bc4ba82f5033206bc0d883a5036e24d4171927b152a089457441b79416287c5a08a1c81df03bc0cc81eb12ea06ac1ed820e82871c1428494b881df25d405680ef036e303a077c199036a02b44ba824105ea143412a821b0d1a050c2f8833303ce0794186897505ea14344fc85d705da19c41278031270203ba10dc24104362d0459982e306f60e7a10dcb3704360de41cf42418e8a29fa118d4f105d508965a08ae6843729fc1718c0c841f2b9457181fb8f2e464418488c9206e41fc85a86d322020a3a0ccc2f50332070e02683aa8333000c0cc82f507460e040ba419985ea09f203dc07b232105d60568c8e82df02a459a4143838e072c32782928257050c09595090ed1050e0958d1703f6346a095cd252a123a5a071c4f7026e52dc43540ad8a96008c05480ad0a6a04ac8998cb6815b02a48af816f01c602a4011814d0de6551c2598af102360edc0a180ad232621ec23c817515d5050e54b8b210332050a0b7c0a922be02a480c80a90de6551c259811b02dd066623c81758a2a219a0b7c0a909fe008c09e8199030613d43d98a8d24262b32095c9590de6551c9128301056a04ac188416b99b2127427f89590de612cc38782b5205e1734694830681c7038c0a6d019015104f645e8225155104268af80a881c7008c0718a33150a02a4945811b2a92435a071d193015214d489980a900461bccaa384b302362aa427a84f7151900ce09e8032818f416c387929721dd02a6084803b27b200ec1b280a909de008c3fe886310ca41f481b94492322031a064c003194102b68c98bee8077042401d814d0046254c1b284ef0ffa21942f7811110c641f48c88cef167900ee1b284ef0ffa21940a6907f007642f49da403b86ca13bc05487fd10ca41fc81b88630ff6008c06480ad28922c2c181803a815b0d9427782fd015903261b284ef01521ff4432907f206e218c3fd8023289203240718b0a819302a41b284ef0ffa219481b944920fe218c3fd80e300460324583414d8006152c011888482872ce42a68b20824315dc4ea4119825a05b4089c04300820a12088c1cd038e01ba056d3a7058502a608480ad06ca533c2778023015228ca056c0ad06ca044492b93b50da64f3c50b91890006008c2a588d911ae28c467b836b00623cec40293790c1504461b293d924ae0d9482c800300462a5c4ba80230012095a084d25706c902b6056850d06ca008c084811124ae28ca088c6ed0342008c8c988d910890426056836502122a1454190751efa09d4369886310ca0a3c3fd903720fe0f72084cd8706c9038e17a803a8193008c13940ad815a0d940118d871efa218c4328fb1206e044c63440c784462c2a056c0ad06c900ee001803b155102b67be886520fe40dc43187fb09de008c82c80ad0516) (q (ReplayFast.packedGroup 6 0x94e148805c82ef095432c402b8076015412c817705e200ac08981d30e3614c42fc872d162900ae08981d30e3614c429f810f0246094c015818285e3015412c803b02ee044c17882f3021d0bfe61c805c85eb195c02e42f3a3da094e245825317650bc602a803b02264644467903d22ae460458a42ef835a307c94887ff025a02ba129c50504a64bc45de4253824613cc24b825285db14fc37e813921c62d0a175c8bf009a1bac79e900a84b300245e2417780aa00e2089c00917a5015601d805502262a0447a824a82273784019805d019601346c988a10ef234ec0898ae700fe2faa089c03300ba01340658d93261a092a02ac03300ba00ec02a811302ee09642b78b3a84b300cc20f805c82ef286c5418177145d044e6f0803a81d70dec26140558f6200ee35e803300ba019c60580030e3e03ac59983792462015401d87c104b24542075ca7b05de0dec60686bd0066019c605800300ba032c43c86d30066044c01840678d7a0bac35e806702a20bb40758a7b00661ea402e42ed8d7a0bb4884406780ce0dac812837b1819019e57082ef166653645ff865d00cd0bbe35e800309850bb600186bd05a20bb41b5803a85db409460686bd05a2000c1bd803a85d74f6460642e7a2be02a46068b41181506660a3809502e2066409480af05cb298401342db85121c4a056c6ed00664f7c2d980ad0e4a0092056c00327be16cc019938d015a00c208bc11706090b5e7aa8ea904ca3c4203bc62702e9004e009807681af004c06b40e78026039a077c01301dd032600980c8818f004c06341d180260742165c01306890b0e00982e4857b004c50342b58026298a157c0130bad0a6600982da852f004c31f42938026559a146c01312a10a2e00983f68513004c87742878026308213fc013170509f6009870681b3004c06c427580263402139c01319ed09b60098cf284af004c1c9424b802623b2120c013072908ee0098622844b004c91e421780264eba108c0132441083e00991d283f7004c89241ed802642ea0f5c013208106ee00990dc8357004c446419180263e020bac0130b1d009e009802682bb3aac2b68f1282b751f45d88bbb08da2f2a0abd4a129c2296209dc50d0e2504c66498c9b04b230d2071c5a5007a085c1f692cb2a31034e0098ead0cb2161c30d8a62815b0134821409b85e6017203ec2930936017203dd31307210096183830114ae07a2010c0130e8e54e429985050b95006e07681b28027004c00d802105cd006e93d80248027009403e8021015a004c471809b02b62362009c02502b600944b8802101a6266423c807d00fe152c03d8013003602740ae81bb09063432069c0ad0042152c03d8013003600944b8809d00fa026c0ad81bb284a2502056c021015a23fc0128971139201f42a5807b0026006c04e80d3284902b6012807d004216242c685771c261164234813b2a6603541b591b710c63ec4a5580090159034e0ad81ba815b056c49f409b86ee40c203ec02100f601f2012c02100f6009403ec00912250096010807d004a046c1d880090246226c4d0407d8012238a012c01b002601ec056809b004200244d8895d00fa0092056c02100f60574009801b015a01cc04e85090c0e083c234848515360b9a056c021001226c40c88025804a0b9c01180e3127d0096010807b02ba0ec40098025122e103c099899908f6120467c40218066004c010802500364e6c05685850aee00cc03d813101a6196451a8013003605748d8809d0449034e01980130042034c02e857702ad04c601980130042034c02e857702ea04c40abc12105f2055a098c175015a00cc009802101a6017403d83b10b0a00942bb8659201604c429c8365026606d488482f903d205742a283b1076a127c012802102fa215439f873d2afe1eaa0bac03300260084012801b2735055e0f4817507422e1a090c003031501ee01b807b035a06ac0ab407b82ba07ac09094d700f504860f581b100660174090836303da322447941ed8762402c054407b83d606c41d88d6300f602a44a58b4113e907ae0f581b882eb017405181751ac907ae090813083bf14343da418b98ae0a5c02e413182ba0ec41da9524824314340ae80130042034c0198121026206b40abc02305cd0486009802101a600cc286815d0ab60b9c01180130042034c019850d02ba156c17385890b1a15dc0ab93db0722048409a845f01aa11a400491e3127d055e1c4937f1cc104c697881b8820f0c4414740ad82ba120c33d845e814b10cc80040a385324bac02e408983c6028a02ec18b014a0024083805d1306000c056808902ad02b68c680ad262a00c2044c0a5031602240fd8ba4815b0ec498583c8814b002408380a909fe127402e83b1015a1bac29b800323424f7c98580a50342138430f90ee80bb0024083805d011202a480580ac8113000c0048107031602240ab8031203207ac4c1898502261b4c85a88c1108e387c6778aae8227406400193b50e1e044c9c78115184e0c12044c0030dda4a4a02ec18b0012041c04480a9174a017437481ab0261017604481eb0012041c054818b174a000c4c1805d02ae46444648e51206e41fc0c184ab216901769ef918d0dda442403c805d2a724c0c0fe413196ee2c12044c18b09fe402c0ef81ed174a1bcc25c813102ae062c13f818b130626140048089020d) (ReplayFast.packedGroup 6 0xbcc17d830100721b3c012403985f60bcc03d80c9007202dc1b840c9824e01ec00182f305f610fc181805880730bec179830124f6087c00182fd069a0a1412f8039008e0cf429a8e348073087c00289bf02ce002412f816902c200e4a158a3880f701ec0e5829d0c421abc35b92772a72487414485db03d901ee35b921d2a7249dc03d86af00060bf493d863d05124cb438a81ed037a135c2ed82a7054a29d40d3937f1c9d01fe28682ae80f7000c1798353038e4bba03bc00d03d100e60dc801980462d4a008c5050022035c00c81d5002249ec28285010a36148c29380391f521bcc378880901b20a6414f8077282e0a0c0c740398e061ca439582250e29006629881d50022006437286f10721006601c837f1f52141400c81d500221c0c3b19233070e01de395854703da032408240398a0a1c0c38a81d50b6e00441bf85050ab23ea401c8019009a1bcc372832300ee05d482681430a4e3f0403d84a7088501ee0ea80110b6e1b940268505003200e47d4855906fe0c8c03b817504e617241c385470b9a173c0c58049036605240a28ca9004d01de139857b0e560b9c15a8197112a01dc0c580490366095c0b940398a0a380c052804d00fe00e4129807b0a0a14c47d48703003200442a38715042e0ae416585cd033603260d9814502c20c1201cc07b0a0a14c42ac84691f5201fc38193130c5e00640ea86d3002249ec026854704ee1c5410b85dd06d6032438c87230e521cac0dd823b04ea08942e785cd036e04d40cd81e513d60b2406a8039001203ac084816314ba1cccab1410985c634840848f0081d72d5c51b8aef169e132457e403991b6096401c80eb069609ea075cb15176608fc5de40c9802214143818715209a0754919861b03d9020e7878d211e261dc475e407b8eba141400884a10e0601ea03fc5050e064c4c0ea801124f6083c0644019871a004645080832582117402680090022006404e81cb039a265448788e100fe0e1c1aa4083955a49ec3818505009a03ac0e18009132a238423d92f101060e5c8af899e872f265427888e112761c0c4cd84c9108204420a6c009136503ae2c381cb038e007c2c085790066458c06482c3068a028a041c8e1133624ec4878083132901a61cb8069143e234c1c180eb042e2862075c069029a287a034c009142200cc0758a1d073218d4034927b1432008c5a08a0a87333c8407594b3143903ae1cb80eb27b2287a075c39901d6282c8c9908114310e660048a1101d6092c0da40eb800600240758a10872f0024508439580462d040b1424b83ea092a1c9c6270d7d0e3e17580ba871b141406b438980060e220fec5ad03f90e26619852119290e16115830c800f000c003437f800633321bec041004d0dde6e9825d1ba10dd60198031118a4bba1b9c0ad1c410dc614085730b0600921b7c3150a5901c626e84d9094601c21b6ca4f1b690da6310836282db00fc023816c86cf02dc0af435f82820d7a173c72b05cd0b6e0d082da811b11b40464365840e23da07ac0f5006501de0e5807686c70a040194361839a1b2c0ba41fd834207f2161c00305850d7e1af85110e590d7e29f86fd1066503a1adcb4114b90cee0048bac863f324c64a825b1989077606881dc85db062c19c807c80bf1084298805e8537048c176407180e2009a12fcc93198a097c63641dd83ba0a6a106cd371a42099468a40778b9201da032c02314b1017e02f820d0139017e02f806485cf151c3129232859f059c0de40538012014a166c54508ad055e217908e812f055c166847f052a025c52d42cd807611fc14ac295177611d452c429588fa11c452a415b8012056a136c67904d909c62d9817684ab000418f8f1884131a847ae417f80061d32087c00900462f32054c5b303d20bc2034c17f152a02a4574810f258201a20bfca1b021e15bc019410984123af2054c751005700ac02a80a9021205fc12a833b15d109561bf906f168237e48b78ae682ff042401580550152152c25b82e6821300ac02a802302fe042454a417f80560154011919d1675044e16682cf066609c2015c0090226095458a829502fe00ec175802a82ff41bc1bf90ad02fe2afa14ac00904aa2c54089829525ae233a14ac11300122f4438d825521262c5212ac0090226008c01d802b05d60a545e8402584aa0092069c2551ff9032612a80d280bb032402e40338066017206fc25501bd01d603a805c86b309543bc435784aa3ab20afc25502bd0d4e12a930c800b0954002435184aa4e321a6c25527290ba612a82e8868f09543d340f584aa03d21a2c255242d0b86170805c85a70b4c02e418f831e0172146c28d00b90d0e12a86128447088c02e4341987e017219fc25518dd0cf612a92e88673095494c433784aa3132199c2551f0d0cb612a90ce86570954a2d432984aa5072193c9e900b90c9612a8b8a864309542f6431f84aa4f220fec25503f90c7612a8d4e863725cc02e431791de017218ac2550c510c3e12a938e861b09549cc430b84aa492a180c25506010c0e12a8fbc8183095406042f78c8a0172141c28300b907760ee805c83cb079402e40d181a2017213bc27700b909ae135805c84e309c402e424f849e0172126c24d00b9033e067805c83b7076c02e41e984aa07a2179c2f700b90bc6327805c85370a6c02e42918caa01720f3c1e700b9)))) (q (q (ReplayFast.packedGroup 6 0xf46001951e862f000c18b436d80060db21e4c003260d0f1e0018d6a878b000c73c43bf80063b5a1dec0031da10eee0018dae8773000c79943b5800634c21d9c0031ddd0ec60018f0e875f000c76943ad80063d2a1d5c0030e8d0ea6001874a874f000c6d843a580063d3a1d1c0031ead0e860018f16873f000c69c439d800636da1cdc0031e8d0e660018f38872f000c76c4395800637421c9c0031d610e460018e84871f000c753438d80063a92051c00301450e2e0018d1486eb000c74c407d800601f21b8c0031a890d960018dd886bf000c64a435b800633021aac0031e890d4e0018dda869b000c665434b80063bfa19ec0031a5d0cce0018f128647000c79b432180063af218ec0031e210c060018ed485ff000c6c542fd800633c217dc0031d510bce0018da485e3000c76242b980063b1a157c0031a310a960018f3484df000c6904255800636ca11bc0031b4508a60018ef083fb000c75c41b5800635ca0d1c0031a3905ce0018cf481f7000c78040e3800634aa03fc0031b7101be132816c80b3000c774825b1e01009638781fd0632009201ac18b006500c6018803500b2000c01994b102d901660018035006600c40d184a702e500c602c8035006600c40c582f901e900c60018059006a00cc15184a700720be414f830302da00c47b0830f1eba263c34787610055016600180350066550402c80b702be00c201ac06f00fe00d4001803300623344666837502be231421b8433087202d47588f5104de187c79d80e31eba1adc1964035800601fc03780330c42403c151803904e20cb47ae80351ec101fe001806f006606d407d81cb0c42403c1949309002a00342d98e2103d20b1c15c82b10d86090c246807f013908260018f190cd2364a07dc003036a00cc63c8c711c2e0124219830b00623c646dc8f5d1eb208a407d41b5800601bc0198321036a31e46388e17009208ac11b41b5800600cc8079309061e00c207dc003071603ea06fc003197501be00186510a7200cc03780df015a192c9ec802b036a10cc104423786160b22104c003006600c412a8f59046e08220dac0030c96194429c803300de037c0e38191074a31e419482b92982000c019853901be0e9463c80c1070202b40f083ab036a12dc1528099089901be00182d10ca2192c01982550a7201ba0c8c0030a7207ec0c886e70e91064600181fb032244e2037c0030dda01ba152c0030061031e00186ed055e19041528437201604540d08285018e5172152c00305490b9e0018f528597008c5d842b78012008c5dd42a5a5de0a9215ac0031ca5021e0018086855f000caa082a4854f000c97741cf839e2d620b7c4f102dd0a96376800305fe1c9418342998006259c178407183960dbc15b807081f73b6c07d8364852b000c69d428780063c6213ec00300920aec03e408b82a602169af87db0f0a185402b808b010a11bc23d88148177012c1854043808602ec114857103d109ee1748fa284ef49ec710405b8006071c0e5805a84eb000c521422180060882139c003197d09be0018f5884cf000c638425f800618e46d542598006068a12bcbcd14ba11e45da42538006550211fc3110b060a0210dc00300b1062e0018c228003000c0004025831600e4001818b04360a3c2d6802503860c72012c21b0b5a142438887010049062e001821b0b5a07a400683710315086e11a8217800605ca01dc0230075083e015820184023dbc7b686931e4908067b88f270d1e1a7479441df8afa15d40fd82fe83b30a2438840bf8502506406080be83ab0e4c0c5406b8a6201aa0e6c505014907163108176809b013402c417382e63c620e1c5750afa1822035c42300d506ee9bf800900460dec5e740798c8201e43768286836f2bbc5ac906f16a5066e28e8332833315140e2418f80462af20b9c17302eb000c6c9417384ce05b60018f5e82d32f340e9847d004607240b481ef01ba4eaa0b4cbcd02d22ed443d88631f62008c91881c882d32f340e9847d00460724a4292790589058e004829482c3216404d415980122d4a0a1c0391011049e286821a8233071c0e5807c817708a49bb409780060194653406980ca28940348a59023202ec52f800311c20e5493c81cf14ba196c4c38096823301a40ac8a5880d3297c0328a2506b60e3c0328a2514be380c52a806914a6445c0ec8a5a80d3380c52a8065144a297c27883cf06bd01964708065024e297c03481ad2322232483f908114ba42d43ff86d3252204640574135835a141c0cc4069824e01a4032412780220192034c069026a4202034c12700d104d603481bd0006238409386ed0041049e52f9191119240dc83e8a5d29e2412405d41098a8e16bc13e8342820b14ac1994039a4f6000c1798127007215cc323810510ee5502082c039024e041400182fd0c8e0bec08480a3053a17ec1004127807216dc623410980120062053c0a717a9041693d800305fa329a06bcf5d1ea23b6c3b88d3a806b364c9778eb105420a7401a85991b72424476d407b80063cea01cc07b05e60bec01c86f301ae0d34082833728ba0c12082c0d724f60bcc17d834d00060bcc17e9541053e0a8405b8fa5068a05b4130811704dd035e00182f301ae0162075c1b9098903660de84c481af49ec00182f305fa0bec1818351064610fc35d81df1485032619b83048073) (ReplayFast.packedGroup 6 0x61e002899a82fb001449d4179800a26920a1c0050285056e00281b282b300145dc4155800a2ef20a7c005178104ee0028ab8827300145874137800a2eea099c005179104c60028bc2824300145df411d800a2f3208ac005178d043e0028ac0821b00145884109800a2c6207ec005151503d60028bce8183142453b40b1800a008c5e740af8d921b3c147407b8442104403b40658f5a01da019cb090035006600890c30012001401d807700ca178c00c85dd174e00cc38183870a8e124c058807b054a0cd418081f3015e0c440bc850d021902be00287030e521b943b2813b0e260b0426b81a680f72e9c24982a5174e124c20980b080cb00145d38033070e019400d80f5015e01ec1a7818f0182124c20940f5800a019400d86e503860c8c806834f031d02be00294950e060e1c2a383112606003c0bc89eb186d019600291d7013a01dc01d8ba70066008c10980db079e0e1c032863502da0f541a3865b0ec2146c291852b0e560424138830680cb00148eb809d174e00cc0118213070e1c7c03288bb11821fec3dd80af03a2124c17340af83b6098c142830902360d740c38247018a0b4a032c00503b6026c8eb809d174e008c109871f0e6a1cdc369862f050a04540ee8065092602bc48082cf0059037e00281ff0349036e00282b68183051c28687030022037c1aa8493059a06643b0852b03fd02c63818011070e3174249835480431bb40d0802080ef00240028077132a02c405fc6ed004102c6002834d176a01dc0088bb70e3614fc2828a5301ea0304586899713260dec8c888c9206e448483f884d0a624bc41018737016217e42ae80bf26ea2adc0ce87e50306036c08e40f5800a2ed403b8011176e1c6c93d8bb31e425242060c005176a001403b801116822eda03bc0f5000a2adc0608077250a055207ac0fd1f6203d207ec00510c603047be915f175d03d6002807724620552060c00500122ec205fc005067502b600281bc8037002400280ad153a006c00c8aef02b2063405f826d11b603044318fb101ea180481240f5800a2d5c00d80190f9103060028849146d02fe0028b59003600645778159274a2d0497090ad16ae13d45a8900b07862d32056c0050036056400c8aef20620dac05680bf0d1254ca05fc005036d02b6002801b02b200645778b4f146e028609b8278803749ec050848b000a030405680a10a0600245ab88db0e3602fc00d8b4f118e2d4433288b71192232c2f790f1019304e424b84f31c5206fc85c88308037001405080bf02a21eb400d8f948143001400480bf02a2028451b870d052903060028009146e02fc0a880ad01922d3438680a109f203045a783cf05d630c414d8b508183001400480c9018202fc0a880a1146e1c342408d3e818300145a68a3708f60302064c48b23d902fe0028009017e030693d8b54817f00140048a9d0182001400491ed16ae157c00280ad001206b405f40c1800a002454e8005015a00242408b4f0cca14c43a885f9039e2bba05fcb4115dd02b6002800900222d62054c31d04de0fbc1d8409d800a043a03bc005059501c600281b880df020414a406b850e03f40ba4055800a09d201ac00507d100ce002815a802f0ecc04283ae802b0cd419782f0800b005c002803304a6005405b800500660d140644015802e0052018c5732a5d005e00280350062015401982a724f6188400b4055849600c201ac1cd00610096143806f0725005ea9c8176802b00cc10d80058062001400a80f5006600d40568277004a01c413b82810ae601ac0f44015800a00cc00a85ad03d200d40068369061a085a00ac035000a015400a8077015200341b4401586e600cc38780150b6e07a400680170c4e083a03bc03303aa1c3c00b80718b6e01da02ac4a7006b00d493d8030806b00c401a8005015a00cc2d981e9001e00341ab8271006e150c0d785050a62228445884db02fa187a01ac00501ea00d200bc363024100560088030800b0014163803103c2078c17c82190362150c1c18381006614c4450927b03be01542ab80c1013a04c41588243017e005400b817d00e102fe0188383114214c42a18381038e00cc099838908863f0492780bf003a0a2a05fc02704a202fc0ec41338a86071c1b48277003a493c0c88133029e001c2e6413180660be400283d2820f14b439e8342813b07dc04e801702fa041c09881212702018430f85d10d15041e194838906dd030621380c10241015601888a10a62078417c8033117e399c06083d2800b0b1c01881e103c60be410c81b10a86152c1c1838100660ba41858339000a0cdc05c814f0a62228493d835900aa067ca2e83cb0402400421d84cf09a20d0c39e8725020d080693d8531094e150c2ab843309020c7c100822b0b9a09ec164420184860afc100419f9902067a0efc53125e2120421084fb1ccd000e00181de80f3000c03c41d5800607521f4c0030b450f96001875681af000c06b4119800604621bbc00306ed0f8e001877c8107000c04140d980060362075c00301d501b6001806c83bb000c0ee431f80060c7a1eec00314c900b6001802c842b000c10a420d800608321edc00314750bb600182ec867f000c19f43d98006200216bc00305ad0c6e001831a82bb000c0ae4021800600820cec0030339030e00180c287af000c4e7400b8006002a1e9c00318f1)) (q (ReplayFast.packedGroup 6 0xa8423384d907c200347d280ef00a2015c00c94a280af07d432881fb022501460fa80eb0ca207ec0cd8210801b151429c800d062a12d40cd83a8809f1084027804b807a031a024c469009201dc034847b08de012c93d815500561a245c88fab09a9013e15182a108c5012e024807700d211ec23c803900cd006600c86f51f810126234803929020ab48f681630055011e04c800a807b050c119800a806701a40048033007a06cc08e809d034a05a40539279298606dc9f481a68067011c02481a5236249ec0d7803d0065012601e927b035e0124019c033034d0126023803d036605ac23f4047807a06cc0238b770349011e004927b035e01dc034847b008e069c03480770a6212040dc810f00be2d2a023d27b035e00cc01ec011001200f40a6806902d2011c136810e808f0044004809d034a04740e080a101aa27440d3403d80ee0024008811d09ea1ff44318fb1013a48c40d24033836601a400486c7034a11d40a6872123220dec46488cb0bde43c4298803322be06e409a81150916006c03b81a102dd00ce0d986650012043c34180770a06122c06488c7022900c61278016805f03ec0e180c3066500b6376864b075500a62858076802f01f413382f6802b08f4019400b805a00c400580151c36050c11380d6802b00b400a82a9002e00b400a82a30d66094c2d3804a802f00c40058028802b0054016829d002d0056018800b002a00a60e6807a802b005c005802d028607e41178015076a0e2c1cf82af007a1694150936b02e500560168143045e005c018800b053e00541cc8397066a0e6a00ac143045e0a7c00a8375078a0cd41c64015828607e411782a1005210cc0b6859f005e011c9b58143053e08bc15c83bd028608bc00a8337016e08fa023c02f07760bcc2d2939d26bd00a603480b7068a00a41e883ad05f60c041d183a70b4a4daa014c0f9046e0e741dd89e305e5005e018800b005a0e4c1298017073e0e942d2802f028607e421980490745005e12983930062002c00b805100160ed401e85a5005a050c0fc822f01c60abc9b58028802f0e4c005802d00b601ec023802f028607e4117804f002e0eb418085a500ae4d2c8019516802f00bc0278153002e00bc2d2804987de075a023c2530016016c03d80490062011c035806d07de01dc21c805880db0e9c1a980b3068901ae03480f906b609cc1a98345016a10e40638324808f0eb41b2804700d203e418583ba80b7094c219803080a310cc03d404f854a0ee41cc89e30571012e06380d28093002c01686b90d6e01ea018c175019601a2014c17305560cd419e400b852a002c0148174801701a4078800b005a0a8403f400b8016062c014c029005a10b4025800b1f4a01a41ee83db01f20c2c1b64029805a00e400088a1033e3f0200cc30300a216e411a853902fe1c9c06082da801700a4024800b086e01a421583d70b6205dc30e849d03323f8c00c802b009e06548af815a803310dc034842b07ae00a41e18019002201c2005c069005210dc018800b096e0084056404f88560f0c035807680630124014843700421bd425b8069015a45b402d83d701ce3b22014c049086e16c40418fc1079600a4027842b086a10a4018806d038901ae23d806b1a7d01b68f6800080d701ac23d83a6806301dc01683c9018e08541f9832b01a601b401883e515ee0f8c0fc808b015202140a9837706e102a60fe825d078d021604281b501fe01a2045c3950722022c1e240838856012421a805880d703e407882fe80b3543c0004049807200b60358049086e0124035806900b200b405983390532000402c808301520742041c06905ba06f202cc049086601aa024c083015e01ac012821f00b201241c281bf00ee02ec246848b000102be05d842d00d5020e0358025043e01640248385017601a4216815c80b3009403584a7063d01260358025009202ec19c84a7061610c47ba816d00d602ec21681a300d2097c07b80250106016419085ad0232040c057823b0591040e18c81c6810701ac0ae8082817701a40b6806b005a02cc05d833906160bb4106804b04fa040c1d883a109220acc40b812b18aa0c8205dc0bb07ce01ac034802d016605b418e8d3f05aa096c1a2822906a60aec1d182b30602015ca3387db0f0a1b7c15240bb80d601a401680b300ee02ec19c82d6817702ec034806b005a02cc0818339041902ee034802d00d602ec05441c983f644ea0d1c26f04b6068a035c06900d6032c17e415d80f60574219816d041a096c0e4415d80f6073c00081d3016610cc450816d00ee099419c815c83a7073c00080f7077609541f881d1914201da0e7c07b091a0f6403b41cd885a035a0dfc26f037e0cca0e4c4a70345071e198834a812f051c04b415d841a05741f8838e8187030c1df41c3843a082c19040fb864603ec10382b8837f0fc41d8414b8b2a0d7a04bc14b05c901a604b8009002201a204bc009012d06f6008802a83771c0c99681d120b505560048154837306b45624005800a06ea0dbc00504ad05a60028168814f00140534053800a014a0c7c005031d01a6002806882c700140b140d9800a0362075c00501d5025e0028096829b00140a641b3800a0b120d8c00505b104060028100835f00140e941a7800a07ba0d2c0050391068600284de8333001499e4191800a24f20c6c0051271) (q (ReplayFast.packedGroup 6 0xac03482e30bc602040fc847b001e03f435486a70c5e19940208481121225e469f80d100cd0016000801100d20024009802b08f62ddc0998531010613c4019801500a212044bc80170036020469f806701a2001200bc0830066023c034401580d2050406e92071efe0234047801a802749ec000400f800605440ad800100121414007927b0ab600ac0268001000605440ad9081006600440048013045a0422009c001002201a400486c71c56046c0918e010265003e001800102a2056c0324005884246a4148843d008a017a001c069000a001c00b8003010600cc003847b0026007400280190492076c17086e501360c140188241001e089400a401d8016032c16e873b00e6081200cc013010608c401940138006001c0418033000a1b4c009801902361c7c0c180170f661ef40ed87fb1186098c39b83090c5e0d7412380a300fa033c068816080331b4c00982e1002f006c734806e8027000423d800b01960b740398e69019a22a41198312800f07440004005938e0002001c07f00030014001800700020402001c005001202c4000c001000600cc3cb9191061223241a4828e800b01540008013070e0012009c0550002001c00180330e3e0924136802b006a125c0d88049009609a429d84ef1efa2aa4a4b88bd10c621944338125023e18cc31886d30daa1fec09f9037051e061418480ab01e60d72003c001000600cc6fe923106f21b4c3e08b67051d001612481ba8003046c02a8005025a04a410f800902f20154000802903061ecc7d8907d246246440d880b1028e0e1c13f87030526149402740018002001601180928003015401b80050072001c0b38000800f00240028007006a00e404d8055006e01c40a3821f02f21434252923b00260a0c13581e506fe01dc033806103ce017c4c7843f051218b434083c080270154004803509e200dc002800700d201c401c802b0136006c04085e305a205e414282610da61b940098017014618bc1468827026e10840768046802f051c14f82a1022e06a2009c003289600ca003c005007200ac01b8009000600cc10f817900aa1434005801f0c6a01a40b2816702da01c4065847b028602548be8089118a01e4031801905fe18740ab4005806e0154004821f02f21434009801b003a05940b38005000e15c42bd8351004a313c03d814a800f001c1878043005d001e142802503da188400b400580aa004c01b801d000a001c0f28066800f059c0b2801b043e1434142826100621bc41b08c4f00ce059c01f8006800b00dc10f801d00aa1434034807106fe01843818004803b004c034806f0035004e01b8055003a004c04881f100160c9a00ec0550a1a02540a38070802700dc0168069003a01540048179000600cc038814701ca0a4c0bd801306d603d48c888c9206e448483f944900e900b601b80550012000c01981790a1a009c251812900d21c7c03891c906121e5c07a8ba704da1c0c01582bd0bc233ec0ed93688027051c8fa40038006462402a4003806a000c7be88650bde13bc00680550a1a00b4376802b022201b4393803b02360a140f3806b05b6016423b80351efa218c7d88023002648c408040138ff200d2001c055001205e407a850d16ee06c40a386ed001a000c03683070e4e079c00982da806b015c004803d031e00d201ec009007a457c098404f8292013a002c009016200148c882871052067201ec50d00a600f4016805b006500f6015805b006645b408d8183206e219401e405b827a13d402d8af10c1e226a01dcf7d10ca40dc0c080c50075015e0a88054809b01340c38057017e048202bc011029e4644464907d206e53c4824815880a300440a780410312056c84080508083010402b813722be05647be88631f6248c409c4057808204e40088021029e01465a081208083061c06d81ad01c2014460f8041012e015c0c3808505de036a042c18702720214008826d026e0f0403890e0810b053c5a08121005a008401584bf026d014628281ad01d203940708c1f010a0df200fc00b00a2050c03b815f0472066400f80b9016a021c28280a504a5021e38780ad06fe094c093932d086610e421b9539020e1c0414b4085825205140b8407b853201ea031c085010d0056734957103b6026c031801480ff49ec015404f809e13aa01dcf9b01161b4c1db807e805700ac04c8011007502660de809380e200da047d23106f215bc3e081db013640dc8908316811713bc8f0406b80d60722001c00d0005021600681c481070034111407f801a0c6a03dc00d065901e6006817680ef08cc047406d801a0d02035c00d05e9019e1f3809e80bf0f9c1e5405b878601da02cc5f500ed015e0498076809f0f7c03b404d801204ea025c009031901260048190808f0f84343403d909201a2006c00d007a14e4023833f04b1011e01e800d042d00f6034800d007a011c3108281017a0822023c00d07a600f6005836703ea031c03c8e168033064c00c400d807200340254019832a065c0d5400d8032050c01e862105420a7c14e82a3039600340248021008e124c3288289280a072c3108651051207ac80340478a72013c2a480df020a137416f403d807a01240288d6d001a050c0268493008e0362028c0b702be002a027c071056900660a18239001500362a2853903ea1084a40804f0902012c151829d053e) (ReplayFast.packedGroup 3 0x806900060034065800b006601cc003927b00560b7431a847b02da007406688a90da623141894003800e000400284fb0a5e000c004812f02b61572004d547000b000493d80010006003c004800501fa141c0be80130036076c04d8031002200840848033002a0894372810b04c500560be8015025a04a404d81db006209149b3809103da009c16d824d0aea017200ac09b03b600c417086e5058608949b340138002004c0108032802700ac2f1806908f600240018005021a13c400780fd000200440848013113a229c83e882b011a47ec02083cd098e19dc90f40138002004400180090212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34910 : (runProg 6 (evenMask 217) (s34910,get4 s34910 0) p34910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h46 h64 h72 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z4718,Z993,Z993⟩,⟨Z1870,Z5855,Z1870,Z1870⟩,⟨Z2670,(R (R Z7311 u16 16) u30 30),Z2670,Z2670⟩⟩,⟨⟨Z160,Z3794,Z160,Z160⟩,⟨Z1133,(R Z4899 u72 72),Z1133,Z1133⟩,⟨(R u102 Z2077 102),(R Z6366 u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u87 Z2829 87),Z7411,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z369,Z4054,Z369,Z369⟩,⟨Z1240,Z5215,Z1240,Z1240⟩,⟨(R u107 Z2272 107),(R Z6766 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7643 u30 30) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4348,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u87 Z1606 87),Z5471,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2514 113),Z6984,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R Z4768 u72 72),Z1009,Z1009⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5990 u92 92),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3828,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1177 87),Z4947,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6502,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R Z7449 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z470 14),Z4106,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u90 Z1352 90),Z5283,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2322 109),(R Z6820 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7667,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z772,Z4568,Z772,Z772⟩,⟨Z1665,Z5499,Z1665,Z1665⟩,⟨(R u49 Z2530 49),(R Z7060 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u92 92),(R Z4798 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1993 102),Z6138,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2768 102),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),Z5019,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),(R Z6580 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u128 128),Z7507,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4220,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1373 27),Z5318,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3202,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1756 u38 38),Z5773,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2588 49),(R Z7175 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R Z4870 u72 72),Z1105,Z1105⟩,⟨Z2044,(R Z6250 u16 16),Z2044,Z2044⟩,⟨Z2792,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z323 u23 23),(R Z4010 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,Z5047,Z1219,Z1219⟩,⟨(R u107 Z2236 107),Z6682,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2973 124),(R (R Z7545 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z592,Z4292,Z592,Z592⟩,⟨(R u90 Z1556 90),Z5399,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2490 49),Z6934,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u90 Z923 90),Z4680,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1827 107),Z5805,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2635,(R Z7293 u16 16),Z2635,Z2635⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z4732,Z997,Z997⟩,⟨Z1880,Z5862,Z1880,Z1880⟩,⟨Z2677,(R Z7318 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z164,Z3800,Z164,Z164⟩,⟨Z1137,Z4922,Z1137,Z1137⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,⟨(R u87 Z2833 87),Z7419,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4062,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6770 u16 16) u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u107 Z3042 107),(R Z7648 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z724,Z4356,Z724,Z724⟩,⟨(R (R Z1621 u91 91) u93 93),Z5476,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2518 113),(R Z7002 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z1018,(R Z4777 u72 72),Z1018,Z1018⟩,⟨(R u102 Z1975 102),Z6010,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2725 113),(R Z7336 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1181 87),Z4957,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2171,Z6526,Z2171,Z2171⟩,⟨(R Z2866 u64 64),(R Z7455 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4117,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5297,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),(R (R Z7686 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R (R Z1676 u92 92) u128 128),Z5505,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R Z7098 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1051 29),(R Z4807 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2002,Z6178,Z2002,Z2002⟩,⟨Z2773,(R (R Z7357 u16 16) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z258 14),Z3882,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1197 87),Z5025,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2223 43),(R Z6594 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R Z7523 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4234,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1385 27),Z5325,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4620,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1775 102),Z5778,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2602 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z4875 u72 72),Z1114,Z1114⟩,⟨Z2049,Z6306,Z2049,Z2049⟩,⟨Z2804,(R Z7390 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z343 87),(R Z4025 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1223 u23 23),Z5053,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2240 107),Z6702,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2983 124),(R (R Z7588 u30 30) u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z604,Z4296,Z604,Z604⟩,⟨(R (R Z1569 u78 78) u93 93),Z5407,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2496 49),Z6942,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,(R (R Z7816 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨Z1840,Z5810,Z1840,Z1840⟩,⟨Z2651,(R (R Z7297 u16 16) u92 92),Z2651,Z2651⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z4741 u72 72),Z1001,Z1001⟩,⟨Z1886,Z5871,Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,⟨Z1142,Z4931,Z1142,Z1142⟩,⟨Z2092,(R (R Z6398 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2843,Z7428,Z2843,Z2843⟩⟩,⟨⟨(R Z429 u13 13),Z4083,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1306 u91 91) u93 93),Z5271,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u45 Z2307 45),(R Z6777 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7654 u30 30),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4368,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5488,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2522,(R Z7006 u30 30),Z2522,Z2522⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R Z4782 u72 72),Z1025,Z1025⟩,⟨(R u102 Z1984 102),(R (R Z6025 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2736,(R Z7341 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1185 87),Z4962,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2178 u46 46),(R Z6542 u92 92),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2872,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u90 Z505 90),Z4190,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u27 Z1362 27),Z5302,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6849 u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3163,(R (R Z7733 u30 30) u92 92),Z3163,Z3163⟩⟩,⟨⟨Z822,Z4576,Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5756,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7139 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1084 87),(R Z4812 u72 72),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2018,Z6202,Z2018,Z2018⟩,⟨(R u102 Z2777 102),(R (R Z7363 u16 16) u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1201,Z5037,Z1201,Z1201⟩,⟨(R u107 Z2227 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z7531 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z565,Z4246,Z565,Z565⟩,⟨Z1430,Z5376,Z1430,Z1430⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6922 u16 16) u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3211,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z904 u26 26),Z4658,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u43 Z1792 43),Z5784,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2612 113),(R Z7193 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1125,(R Z4888 u72 72),Z1125,Z1125⟩,⟨Z2057,Z6322,Z2057,Z2057⟩,⟨(R u87 Z2817 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z354,(R Z4030 u72 72),Z354,Z354⟩,⟨Z1227,Z5199,Z1227,Z1227⟩,⟨(R u43 Z2244 43),(R Z6722 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7599 u30 30),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R Z614 u92 92),Z4312,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 Z1576 29),Z5413,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2506 113),(R Z6961 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,(R (R Z7850 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u87 Z968 87),Z4702,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,Z5839,Z1853,Z1853⟩,⟨(R u124 Z2659 124),(R Z7303 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z4746 u72 72),Z1005,Z1005⟩,⟨Z1890,(R Z5966 u16 16),Z1890,Z1890⟩,⟨(R u49 Z2700 49),(R Z7326 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1146,Z4936,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6472,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2850,(R (R Z7444 u30 30) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,⟨(R u90 Z1341 90),Z5276,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2315 109),(R Z6797 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z755,Z4556,Z755,Z755⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5494,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7053 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,(R Z4793 u72 72),Z1034,Z1034⟩,⟨(R u102 Z1989 102),Z6110,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R Z2759 u38 38),(R Z7345 u16 16),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1189 87),Z5014,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2205,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2205,Z2205⟩,⟨Z2882,(R Z7492 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4213,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1368 27),Z5308,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6853 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7738 u30 30) u92 92),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4586,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1745,Z5768,Z1745,Z1745⟩,⟨(R u113 Z2558 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,(R Z4863 u72 72),Z1098,Z1098⟩,⟨Z2029,Z6222,Z2029,Z2029⟩,⟨Z2782,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z305,(R Z3984 u72 72),Z305,Z305⟩,⟨Z1215,Z5042,Z1215,Z1215⟩,⟨(R u107 Z2232 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7536 u30 30),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4256,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5381,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R Z2482 u128 128),(R Z6928 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3236 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4674,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u43 Z1804 43),Z5800,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2617 113),(R Z7258 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩⟩,⟨⟨⟨Z149,Z3774,Z149,Z149⟩,⟨Z1129,(R Z4893 u72 72),Z1129,Z1129⟩,⟨Z2067,Z6342,Z2067,Z2067⟩,⟨(R u87 Z2822 87),(R Z7402 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z360,(R Z4042 u72 72),Z360,Z360⟩,⟨(R u87 Z1232 87),Z5206,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2251 43),Z6758,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4332,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5466,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2510 113),(R Z6973 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨Z1862,Z5846,Z1862,Z1862⟩,⟨Z2664,(R Z7307 u16 16),Z2664,Z2664⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,Z4719,Z994,Z994⟩,⟨Z1873,Z5856,Z1873,Z1873⟩,⟨(R u124 Z2671 124),(R Z7314 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z161,Z3795,Z161,Z161⟩,⟨Z1134,(R Z4900 u72 72),Z1134,Z1134⟩,⟨(R u102 Z2078 102),Z6370,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2830,(R Z7413 u92 92),Z2830,Z2830⟩⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,⟨Z1242,Z5216,Z1242,Z1242⟩,⟨(R u107 Z2273 107),(R Z6767 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7644 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4350,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u87 Z1607 87),Z5472,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2515 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,(R Z4769 u72 72),Z1010,Z1010⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5994 u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2718 113),(R Z7332 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3829,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1178 87),Z4948,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6506,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4108,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u90 Z1353 90),Z5284,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2323 109),Z6821,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3134 109),(R (R Z7672 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z773,Z4569,Z773,Z773⟩,⟨(R Z1672 u92 92),Z5501,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2531 49),(R Z7073 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u92 92),(R Z4803 u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1994 102),Z6158,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2769,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u87 Z1194 87),Z5020,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2216 43),(R Z6582 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4228,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1375 27),Z5321,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3204,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4606,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1768 102),Z5774,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2590 49),(R Z7176 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z4871 u72 72),Z1107,Z1107⟩,⟨Z2046,(R Z6270 u16 16),Z2046,Z2046⟩,⟨Z2793,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R Z325 u23 23),(R Z4012 u72 72),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1220,Z5049,Z1220,Z1220⟩,⟨(R u107 Z2237 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2975 124),(R Z7569 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z593,Z4293,Z593,Z593⟩,⟨(R u90 Z1558 90),Z5401,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2491 49),(R Z6936 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4686,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1828 107),Z5806,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z7294 u16 16),Z2647,Z2647⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z4734 u72 72),Z998,Z998⟩,⟨Z1882,Z5864,Z1882,Z1882⟩,⟨Z2681,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z165,Z3810,Z165,Z165⟩,⟨Z1139,Z4927,Z1139,Z1139⟩,⟨(R u102 Z2086 102),Z6386,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2834,(R Z7424 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5221,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u107 Z2277 107),(R Z6771 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3080 124),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4362,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1625,Z5477,Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R Z7003 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R Z4778 u72 72),Z1019,Z1019⟩,⟨(R u102 Z1981 102),Z6014,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u113 Z2726 113),(R Z7337 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3843,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1182 87),Z4959,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2175,(R (R Z6530 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2867,(R Z7456 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u90 Z495 90),Z4118,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5298,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),(R (R Z7687 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z809,Z4573,Z809,Z809⟩,⟨(R (R Z1677 u92 92) u128 128),Z5508,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R Z7109 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u23 23),(R Z4808 u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2006,Z6190,Z2006,Z2006⟩,⟨(R u102 Z2774 102),(R (R Z7360 u16 16) u92 92),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u14 Z261 14),Z3883,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u87 Z1198 87),Z5027,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R Z7525 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4236,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1418 27),Z5326,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2435,(R Z6919 u16 16),Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R Z7776 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z5779,Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R Z7180 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R Z4883 u72 72),Z1122,Z1122⟩,⟨Z2054,(R Z6310 u92 92),Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4026 u72 72),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1224 u23 23),Z5056,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2241 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),(R Z7589 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z609,Z4300,Z609,Z609⟩,⟨Z1572,Z5408,Z1572,Z1572⟩,⟨(R u49 Z2497 49),(R Z6950 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R (R Z7839 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z936,Z4694,Z936,Z936⟩,⟨Z1841,Z5812,Z1841,Z1841⟩,⟨(R Z2652 u60 60),(R (R Z7298 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z4742 u72 72),Z1002,Z1002⟩,⟨Z1887,Z5899,Z1887,Z1887⟩,⟨(R u49 Z2693 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨Z1143,Z4932,Z1143,Z1143⟩,⟨(R Z2100 u72 72),(R (R Z6446 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,Z7429,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1338 90),Z5272,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2309 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7655 u30 30),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z751,Z4553,Z751,Z751⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5490,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,(R Z4783 u72 72),Z1027,Z1027⟩,⟨(R u102 Z1985 102),(R Z6066 u30 30),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2745,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1186 87),Z4964,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2202,(R Z6550 u92 92),Z2202,Z2202⟩,⟨Z2873,Z7464,Z2873,Z2873⟩⟩,⟨⟨(R Z507 u78 78),Z4192,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1364 27),Z5303,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2358 109),(R Z6850 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7734 u30 30) u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4582,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5757,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7140 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R Z1093 u93 93),(R Z4859 u72 72),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2020,Z6206,Z2020,Z2020⟩,⟨Z2778,(R (R Z7364 u16 16) u30 30),Z2778,Z2778⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z3974 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1212,Z5038,Z1212,Z1212⟩,⟨(R u107 Z2228 107),Z6614,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7532 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4248,Z579,Z579⟩,⟨(R (R Z1439 u26 26) u60 60),Z5377,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6923 u16 16) u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7782 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4668,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u43 Z1793 43),Z5785,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2613 113),(R Z7218 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1126,(R Z4889 u72 72),Z1126,Z1126⟩,⟨Z2058,Z6330,Z2058,Z2058⟩,⟨Z2818,Z7398,Z2818,Z2818⟩⟩,⟨⟨Z356,(R Z4032 u72 72),Z356,Z356⟩,⟨(R u87 Z1228 87),Z5202,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2246 43),(R Z6732 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7600 u30 30),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R Z615 u92 92),Z4329,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u27 Z1578 27),Z5414,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2507 113),(R Z6962 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R u87 Z969 87),Z4703,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1856,Z5842,Z1856,Z1856⟩,⟨Z2661,(R Z7304 u16 16),Z2661,Z2661⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z4747 u72 72),Z1006,Z1006⟩,⟨(R u45 Z1904 45),Z5970,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R Z7327 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3825,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1147,Z4937,Z1147,Z1147⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6490 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,(R Z7445 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨(R u90 Z1342 90),Z5279,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2316 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),Z7661,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z756,Z4562,Z756,Z756⟩,⟨Z1653,Z5495,Z1653,Z1653⟩,⟨(R u49 Z2527 49),(R Z7055 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u92 92),(R Z4794 u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1990 102),Z6114,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2762,(R Z7347 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),Z5015,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2210 43),(R Z6570 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2885,(R Z7502 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z525 43),Z4214,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u27 Z1369 27),Z5309,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4587,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1746,Z5769,Z1746,Z1746⟩,⟨Z2575,(R (R Z7151 u64 64) u128 128),Z2575,Z2575⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,(R Z4864 u72 72),Z1099,Z1099⟩,⟨Z2032,(R (R Z6230 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2787,(R Z7371 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z307,(R Z3986 u72 72),Z307,Z307⟩,⟨Z1216,Z5043,Z1216,Z1216⟩,⟨(R u107 Z2233 107),Z6634,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4274,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5386,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2483,(R Z6930 u16 16),Z2483,Z2483⟩,⟨Z3237,(R Z7787 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u90 Z920 90),Z4675,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1815 107),Z5801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z7259 u30 30),Z2626,Z2626⟩,Z3505⟩⟩,⟨⟨⟨Z154,Z3789,Z154,Z154⟩,⟨Z1130,(R Z4894 u72 72),Z1130,Z1130⟩,⟨Z2068,(R (R Z6346 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u87 Z2823 87),Z7405,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z363,(R Z4044 u72 72),Z363,Z363⟩,⟨(R u87 Z1234 87),Z5207,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2269 107),Z6761,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3016 43),Z7608,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4342,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5467,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2511 113),Z6974,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨Z990,Z4714,Z990,Z990⟩,⟨Z1863,Z5848,Z1863,Z1863⟩,⟨(R u124 Z2665 124),(R Z7308 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,Z4720,Z995,Z995⟩,⟨Z1875,Z5858,Z1875,Z1875⟩,⟨(R u124 Z2672 124),(R Z7315 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z162,Z3797,Z162,Z162⟩,⟨Z1135,(R Z4903 u72 72),Z1135,Z1135⟩,⟨Z2080,Z6374,Z2080,Z2080⟩,⟨(R u87 Z2831 87),(R Z7414 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z374 u16 16),Z4058,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1245,Z5217,Z1245,Z1245⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6768 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7646 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4352,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1608,Z5474,Z1608,Z1608⟩,⟨(R u113 Z2516 113),(R Z6993 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1015,(R Z4774 u72 72),Z1015,Z1015⟩,⟨(R u109 Z1931 109),Z5998,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R u87 Z1179 87),Z4951,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2155,Z6514,Z2155,Z2155⟩,⟨(R Z2862 u64 64),(R Z7453 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z477 14),Z4114,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5292,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3137 109),(R (R Z7681 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z774,Z4570,Z774,Z774⟩,⟨(R (R Z1673 u92 92) u128 128),Z5502,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7086 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u92 92),(R Z4804 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1995 102),(R (R Z6166 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2770 102),(R (R Z7354 u16 16) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u87 Z1195 87),Z5022,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2218 43),(R Z6586 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u128 128),(R Z7513 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4230,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1377 27),Z5322,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3205 u128 128),(R Z7770 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z5775,Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R Z7177 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R Z4872 u72 72),Z1108,Z1108⟩,⟨Z2047,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2047,Z2047⟩,⟨Z2795,(R Z7385 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z340 87),(R Z4016 u72 72),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1221,Z5050,Z1221,Z1221⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z7570,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z596,Z4294,Z596,Z596⟩,⟨Z1560,Z5403,Z1560,Z1560⟩,⟨(R u49 Z2493 49),(R Z6937 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,(R (R Z7807 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u90 Z926 90),Z4688,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨(R Z2649 u60 60),(R Z7295 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z4735 u72 72),Z999,Z999⟩,⟨Z1884,Z5865,Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z7320 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z166,Z3811,Z166,Z166⟩,⟨Z1140,Z4928,Z1140,Z1140⟩,⟨(R u102 Z2087 102),Z6390,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2840,(R Z7425 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R Z379 u16 16),Z4081,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5268,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6773 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7652 u30 30),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4364,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1630,Z5479,Z1630,Z1630⟩,⟨(R u113 Z2520 113),(R Z7004 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,(R Z4779 u72 72),Z1021,Z1021⟩,⟨(R u102 Z1982 102),Z6018,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2731,(R Z7338 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3845,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1183 87),Z4960,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2176 u46 46),(R (R Z6534 u30 30) u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2869,(R Z7457 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z499 90),Z4119,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5299,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u109 Z2328 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3153 u93 93),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z810,Z4574,Z810,Z810⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5754,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7129 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),(R Z4809 u72 72),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2008,(R Z6194 u92 92),Z2008,Z2008⟩,⟨Z2775,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3884,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u87 Z1199 87),Z5028,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7526 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4238,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1419 27),Z5373,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6920 u16 16),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3209,(R Z7777 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4654,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z5781,Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z7183 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1123,(R Z4884 u72 72),Z1123,Z1123⟩,⟨Z2055,(R Z6314 u30 30),Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4027 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1225 u23 23),Z5193,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2242,(R (R Z6710 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7593 u92 92),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R Z612 u92 92),Z4309,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5410,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u49 Z2500 49),Z6951,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3321,(R (R Z7845 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z945 27),Z4696,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1849,Z5813,Z1849,Z1849⟩,⟨(R Z2653 u60 60),(R Z7299 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z4744 u72 72),Z1003,Z1003⟩,⟨Z1888,Z5958,Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z7324 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z181,Z3818,Z181,Z181⟩,⟨Z1144,Z4933,Z1144,Z1144⟩,⟨Z2102,(R Z6458 u30 30),Z2102,Z2102⟩,⟨Z2846,Z7430,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),Z5273,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z6784 u30 30),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7656 u30 30),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z752,Z4554,Z752,Z752⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5492,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),Z7012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,(R Z4784 u72 72),Z1028,Z1028⟩,⟨(R u102 Z1986 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2749,(R (R Z7343 u16 16) u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1187 87),Z4965,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2203,(R Z6558 u92 92),Z2203,Z2203⟩,⟨Z2878,(R (R Z7467 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R u27 Z1365 27),Z5305,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6851 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7735 u30 30) u92 92),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4584,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5759,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7141 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z4861 u72 72),Z1095,Z1095⟩,⟨Z2021,Z6214,Z2021,Z2021⟩,⟨(R u102 Z2779 102),(R (R Z7365 u16 16) u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z300,(R Z3976 u72 72),Z300,Z300⟩,⟨Z1213,Z5040,Z1213,Z1213⟩,⟨(R u107 Z2229 107),Z6618,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R Z7533 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z585,Z4252,Z585,Z585⟩,⟨(R u29 Z1477 29),Z5378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2476,(R Z6924 u16 16),Z2476,Z2476⟩,⟨(R Z3234 u64 64),(R Z7783 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z906,Z4672,Z906,Z906⟩,⟨(R u43 Z1801 43),Z5788,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩⟩,⟨⟨⟨Z147,Z3769,Z147,Z147⟩,⟨Z1127,(R Z4890 u72 72),Z1127,Z1127⟩,⟨Z2059,Z6334,Z2059,Z2059⟩,⟨(R u87 Z2820 87),Z7399,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z357,(R Z4034 u72 72),Z357,Z357⟩,⟨(R u87 Z1229 87),Z5203,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2247 43),(R Z6739 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2991 90),(R Z7601 u30 30),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z616 u92 92),Z4330,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u27 Z1579 27),Z5417,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2508 113),Z6963,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩,⟨⟨(R u87 Z981 87),Z4704,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1858,Z5843,Z1858,Z1858⟩,⟨(R u124 Z2662 124),(R Z7305 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R Z4749 u72 72),Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z5974,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R Z7328 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3826,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1175 87),Z4942,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6494 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z7447 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u14 Z460 14),Z4102,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u90 Z1350 90),Z5280,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2317 109),(R Z6809 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3113 45),Z7663,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z758,Z4564,Z758,Z758⟩,⟨Z1654,Z5497,Z1654,Z1654⟩,⟨(R u49 Z2528 49),(R Z7056 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),(R Z4795 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z1991 102),Z6126,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2763 102),(R Z7348 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z5016,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),(R Z6574 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2887 u128 128),(R Z7503 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4215,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1371 27),Z5312,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R Z7744 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4588,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1754 u38 38),Z5770,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2576 49),(R Z7173 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨Z113,Z3739,Z113,Z113⟩,⟨Z1101,(R Z4866 u72 72),Z1101,Z1101⟩,⟨Z2041,(R Z6234 u16 16),Z2041,Z2041⟩,⟨Z2789,(R Z7373 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z309,(R Z3990 u72 72),Z309,Z309⟩,⟨Z1217,Z5045,Z1217,Z1217⟩,⟨(R u107 Z2234 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),Z7540,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z590 u16 16),Z4276,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5388,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R Z2484 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3258 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z921,Z4676,Z921,Z921⟩,⟨(R u107 Z1818 107),Z5802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z3791,Z158,Z158⟩,⟨Z1131,(R Z4896 u72 72),Z1131,Z1131⟩,⟨Z2069,Z6358,Z2069,Z2069⟩,⟨Z2827,Z7406,Z2827,Z2827⟩⟩,⟨⟨Z365,(R Z4046 u72 72),Z365,Z365⟩,⟨(R u87 Z1236 87),Z5212,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2270 107),(R Z6764 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7611 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4344,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1588 29),Z5468,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2512 113),Z6978,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3343⟩,⟨⟨Z991,Z4716,Z991,Z991⟩,⟨Z1867,Z5852,Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R Z7309 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z996,Z4730,Z996,Z996⟩,⟨Z1879,Z5859,Z1879,Z1879⟩,⟨(R u124 Z2674 124),(R Z7316 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z163,Z3799,Z163,Z163⟩,⟨Z1136,Z4921,Z1136,Z1136⟩,⟨Z2081,Z6378,Z2081,Z2081⟩,⟨(R u87 Z2832 87),Z7415,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z375 u16 16),Z4060,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1253 u72 72),Z5218,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2275 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),(R Z7647 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4354,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u87 Z1618 87),Z5475,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2517 113),(R Z6997 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R Z4775 u72 72),Z1016,Z1016⟩,⟨(R u102 Z1972 102),Z6002,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2720 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1180 87),Z4956,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2169,Z6522,Z2169,Z2169⟩,⟨(R Z2865 u64 64),(R Z7454 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z483 u26 26),Z4116,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5296,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u109 Z2325 109),(R Z6830 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),(R (R Z7684 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z775,Z4571,Z775,Z775⟩,⟨(R (R Z1674 u92 92) u128 128),Z5504,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z7088,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z4806 u72 72),Z1042,Z1042⟩,⟨Z1996,Z6174,Z1996,Z1996⟩,⟨(R u102 Z2772 102),(R (R Z7356 u16 16) u92 92),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u14 Z249 14),Z3881,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u87 Z1196 87),Z5024,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2222 43),(R Z6590 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R (R Z7522 u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4232,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1383 27),Z5323,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3206 u128 128),(R Z7773 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1774 102),Z5777,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2600,(R (R Z7178 u16 16) u92 92),Z2600,Z2600⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R Z4874 u72 72),Z1111,Z1111⟩,⟨Z2048,Z6294,Z2048,Z2048⟩,⟨Z2801,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z342 87),(R Z4024 u72 72),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),Z5052,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2239 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2979 90),Z7574,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z602,Z4295,Z602,Z602⟩,⟨(R u90 Z1563 90),Z5404,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2495 49),Z6938,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,(R (R Z7814 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z927 90),Z4690,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1837,Z5809,Z1837,Z1837⟩,⟨(R Z2650 u60 60),(R Z7296 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z4736 u72 72),Z1000,Z1000⟩,⟨Z1885,Z5868,Z1885,Z1885⟩,⟨(R u49 Z2687 49),(R Z7321 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z167,Z3813,Z167,Z167⟩,⟨Z1141,Z4930,Z1141,Z1141⟩,⟨(R u102 Z2089 102),Z6394,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2841,Z7426,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z4082,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),Z5270,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u45 Z2306 45),(R Z6774 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7653 u30 30),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4366,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5480,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2521 113),(R Z7005 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,(R Z4780 u72 72),Z1022,Z1022⟩,⟨(R u102 Z1983 102),Z6022,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2734,(R Z7339 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1184 87),Z4961,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2177 u46 46),(R Z6538 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2870,(R Z7458 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z501 90),Z4120,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 Z1361 27),Z5301,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2356 109),(R Z6848 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R Z7722 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4575,Z813,Z813⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5755,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7138 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),(R Z4811 u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R Z6198 u30 30),Z2017,Z2017⟩,⟨(R u102 Z2776 102),(R (R Z7362 u16 16) u30 30),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3885,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1200 87),Z5036,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2226 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4240,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1421 27),Z5375,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6921 u16 16),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3210 u128 128),(R Z7779 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨(R u43 Z1789 43),Z5782,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,(R Z4887 u72 72),Z1124,Z1124⟩,⟨Z2056,Z6318,Z2056,Z2056⟩,⟨Z2815,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z348 u72 72),(R Z4028 u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1226 u23 23),Z5198,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2243 43),(R Z6715 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R Z7598 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z613,Z4311,Z613,Z613⟩,⟨(R u29 Z1575 29),Z5411,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2505 49),Z6959,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R (R Z7847 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z959 u23 23),Z4701,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5816,Z1850,Z1850⟩,⟨(R Z2654 u60 60),(R Z7302 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4745 u72 72),Z1004,Z1004⟩,⟨Z1889,Z5962,Z1889,Z1889⟩,⟨(R u49 Z2699 49),(R Z7325 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z182,Z3821,Z182,Z182⟩,⟨Z1145,Z4935,Z1145,Z1145⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6470,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z7433 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1340 90),Z5275,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2314 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7657 u30 30),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z753,Z4555,Z753,Z753⟩,⟨(R (R Z1650 u16 16) u64 64),Z5493,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z4789 u72 72),Z1031,Z1031⟩,⟨(R u102 Z1988 102),Z6102,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2757 u38 38),(R (R Z7344 u16 16) u30 30),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1188 87),Z5012,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2204,(R Z6562 u92 92),Z2204,Z2204⟩,⟨Z2879,(R (R Z7478 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z519 43),Z4196,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1367 27),Z5306,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2361 109),(R Z6852 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7736 u30 30) u92 92),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4585,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,Z5760,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7142 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R Z4862 u72 72),Z1096,Z1096⟩,⟨Z2028,Z6218,Z2028,Z2028⟩,⟨(R u102 Z2780 102),(R (R Z7366 u16 16) u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z302,(R Z3982 u72 72),Z302,Z302⟩,⟨Z1214,Z5041,Z1214,Z1214⟩,⟨(R u107 Z2230 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,(R Z7534 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z586 u16 16),Z4254,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1484 29),Z5380,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨Z2479,(R Z6925 u16 16),Z2479,Z2479⟩,⟨(R Z3235 u64 64),(R Z7784 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4673,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1802 43),Z5798,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩⟩,⟨⟨⟨Z148,Z3773,Z148,Z148⟩,⟨Z1128,(R Z4892 u72 72),Z1128,Z1128⟩,⟨Z2066,Z6338,Z2066,Z2066⟩,⟨Z2821,(R Z7401 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z359,(R Z4036 u72 72),Z359,Z359⟩,⟨(R u87 Z1231 87),Z5204,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2249 43),(R Z6748 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,(R Z7602 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u92 92),Z4331,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1582,Z5464,Z1582,Z1582⟩,⟨(R u113 Z2509 113),Z6967,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨(R Z986 u91 91),Z4706,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1859,Z5845,Z1859,Z1859⟩,⟨(R u124 Z2663 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z4750 u72 72),Z1008,Z1008⟩,⟨(R Z1913 u38 38),Z5986,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u113 Z2713 113),(R Z7330 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3827,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1176 87),Z4946,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6498 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,(R Z7448 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u14 Z466 14),Z4104,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u90 Z1351 90),Z5281,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2320 109),(R Z6819 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7666 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z767,Z4566,Z767,Z767⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z4797 u72 72),Z1038,Z1038⟩,⟨(R u102 Z1992 102),(R Z6134 u30 30),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2764,(R Z7351 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),Z5017,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2213 43),(R Z6578 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),Z7506,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4216,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u27 Z1372 27),Z5317,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3193,(R Z7745 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z7174 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R Z4867 u72 72),Z1102,Z1102⟩,⟨Z2043,(R Z6236 u16 16),Z2043,Z2043⟩,⟨Z2790,(R Z7375 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R Z321 u23 23),(R Z3992 u72 72),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1218,Z5046,Z1218,Z1218⟩,⟨(R u107 Z2235 107),Z6678,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7543,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4290,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5389,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R Z2486 u128 128),Z6933,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3260 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z922,Z4678,Z922,Z922⟩,⟨(R u107 Z1819 107),Z5803,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2634,(R (R Z7271 u64 64) u128 128),Z2634,Z2634⟩,Z3510⟩⟩,⟨⟨⟨Z159,Z3793,Z159,Z159⟩,⟨Z1132,(R Z4897 u72 72),Z1132,Z1132⟩,⟨(R u102 Z2076 102),(R Z6362 u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u87 Z2828 87),(R (R Z7410 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z366,(R Z4048 u72 72),Z366,Z366⟩,⟨Z1238,Z5213,Z1238,Z1238⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6765 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7634 u30 30),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4346,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u27 Z1591 27),Z5469,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2513 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩,⟨⟨Z992,Z4717,Z992,Z992⟩,⟨Z1869,Z5853,Z1869,Z1869⟩,⟨(R u124 Z2669 124),(R (R Z7310 u16 16) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34910 ok34910)
