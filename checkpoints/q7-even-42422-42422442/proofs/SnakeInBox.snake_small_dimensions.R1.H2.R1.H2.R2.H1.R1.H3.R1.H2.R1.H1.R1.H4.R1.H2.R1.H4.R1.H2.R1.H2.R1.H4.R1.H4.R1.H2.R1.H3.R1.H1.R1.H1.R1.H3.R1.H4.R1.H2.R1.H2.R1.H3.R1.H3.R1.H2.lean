import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s24869 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855211861385427648542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 1062972118612672548) (lf 64325524299827) (lf 64325524299827)) (node (lf 1663131) (lf 8781713133058793504830) (lf 1663131) (lf 1663131)) (lf 115457101795695841518534718)) (node (node (lf 94567463469188) (lf 9298167911833444024360) (lf 94567463469188) (lf 94567463469188)) (node (lf 8523341855) (lf 738678309214519308) (lf 8523341855) (lf 8523341855)) (lf 16040927463) (lf 3293511)) (node (node (lf 1269907) (lf 9298167918430513791028) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769480) (lf 1098966279941685268) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999) (lf 3359103)) (node (node (lf 128105521160359) (lf 9372062998708729348180) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308436063486623812) (lf 15839002732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 139104664330421) (lf 1008911876090257472))) (node (node (node (lf 2483101701) (lf 9298023791147809767454) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025317) (lf 122608297689148) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401457315920) (lf 130857722298476) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375385)) (node (node (lf 1319055) (lf 8265006130714777223212) (lf 1319055) (lf 1319055)) (node (lf 12953526433) (lf 8707601870102859120652) (lf 12953526433) (lf 12953526433)) (lf 62129453998121) (lf 3473749)) (node (node (lf 87421577519247) (lf 9150512907644345892928) (lf 87421577519247) (lf 87421577519247)) (node (lf 7315431437) (lf 130851816718356) (lf 7315431437) (lf 7315431437)) (lf 1080995317913796814) (lf 954870333990141982)) (node (node (lf 59926403964965) (lf 116009215295500) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827033) (lf 1044925280483246116) (lf 1827033) (lf 1827033)) (lf 17114783975) (lf 1080973874818842696))) (node (node (node (lf 9597689991) (lf 9371954882630858309662) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184553) (lf 1071986468652433516) (lf 136902151184553) (lf 136902151184553)) (lf 1925349) (lf 3522847)) (node (node (lf 12013707411) (lf 8265096202707324796972) (lf 12013707411) (lf 12013707411)) (node (lf 954873085387358340) (lf 9395732492) (lf 954873085387358340) (lf 954873085387358340)) (lf 8855486620552901755048) (lf 3490145)) (node (node (lf 1368227) (lf 9372062987713613070400) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297806) (lf 936842191719497770) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194321) (lf 1008913530189774888)) (node (node (lf 130303739076749) (lf 14966423564) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 936842186350624810) (lf 8120901717) (lf 8120901717)) (lf 8523849851) (lf 1135023665269669972))) (node (node (node (lf 13490266249) (lf 7084360464600666636328) (lf 13490266249) (lf 13490266249)) (node (lf 4362575917) (lf 90169080578056) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3359031)) (node (node (lf 116560313360516) (lf 7822284277342989189172) (lf 116560313360516) (lf 116560313360516)) (node (lf 40136939708425) (lf 738668408241160206) (lf 40136939708425) (lf 40136939708425)) (lf 8389533805) (lf 3252619)) (node (node (lf 335911) (lf 9150539936938691559502) (lf 335911) (lf 335911)) (node (lf 14027448521) (lf 1062953976402378814) (lf 14027448521) (lf 14027448521)) (lf 68727329169461) (lf 864790095440904244)) (node (node (lf 16174653609) (lf 122608298491966) (lf 16174653609) (lf 16174653609)) (node (lf 1007699) (lf 1062963873617641552) (lf 1007699) (lf 1007699)) (lf 68727329366077) (lf 1135043458626453624)))) (node (node (node (node (lf 1335429) (lf 7084360459103108497438) (lf 1335429) (lf 1335429)) (node (lf 33538661720085) (lf 1004407181648838694) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980386013) (lf 127556503011396) (lf 16980386013) (lf 16980386013)) (lf 1148553160883421374)) (node (node (lf 10671480971) (lf 9298275998224501112872) (lf 10671480971) (lf 10671480971)) (node (lf 17114325151) (lf 855771899526365196) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 3375437)) (node (node (lf 4093861901) (lf 9372062981116543303732) (lf 4093861901) (lf 4093861901)) (node (lf 876619) (lf 90169885884436) (lf 876619) (lf 876619)) (lf 8523735147) (lf 3473791)) (node (node (lf 128104447385737) (lf 9372026976508780085344) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 91270471270436) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618382004) (lf 1080971125838446656))) (node (node (node (lf 11074084997) (lf 9150485867354883948574) (lf 11074084997) (lf 11074084997)) (node (lf 1098979476296319140) (lf 130856849883196) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123709890896033) (lf 3490073)) (node (node (lf 14026907785) (lf 9371810775139363586092) (lf 14026907785) (lf 14026907785)) (node (lf 614467) (lf 7674611223571009454092) (lf 614467) (lf 614467)) (lf 136904835915977) (lf 3424599)) (node (node (lf 8191210140627843072142) (lf 8855392024062220468288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1495254454881517580) (lf 1044925284241702948) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 1974385) (lf 1080950779503992862)) (node (node (lf 33538124849165) (lf 116010825908236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728711) (lf 8707908128071660404772) (lf 1728711) (lf 1728711)) (lf 1693419988264583256) (lf 954876383787122766))) (node (node (node (lf 11208417415) (lf 9298275992726942973982) (lf 11208417415) (lf 11208417415)) (node (lf 136352328261800) (lf 15973736558) (lf 136352328261800) (lf 136352328261800)) (lf 1925351) (lf 3309861)) (node (node (lf 172051) (lf 9371900847131911159852) (lf 172051) (lf 172051)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3260771)) (node (node (lf 29140078370853) (lf 9371873840927309676616) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465225) (lf 11409817642) (lf 5436465225) (lf 5436465225)) (lf 1085498367919587536) (lf 864785690951942188)) (node (node (lf 7449436199) (lf 1071979316391034894) (lf 7449436199) (lf 7449436199)) (node (lf 794713) (lf 7674728333653995716650) (lf 794713) (lf 794713)) (lf 16980599027) (lf 1080987068958376032))) (node (node (node (lf 11476770955) (lf 7822284270745919422504) (lf 11476770955) (lf 11476770955)) (node (lf 8389107757) (lf 882780298319200264) (lf 8389107757) (lf 8389107757)) (lf 16443580645) (lf 3277117)) (node (node (lf 18790645768) (lf 9298023803242437673012) (lf 18790645768) (lf 18790645768)) (node (lf 57729259970569) (lf 1071934784022216718) (lf 57729259970569) (lf 57729259970569)) (lf 110016824881924623630630956) (lf 3449251)) (node (node (lf 1035920284480454790) (lf 9150666037728258162766) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132506252353737) (lf 1062957274937262148) (lf 132506252353737) (lf 132506252353737)) (lf 136905641320629) (lf 1008905283517022260)) (node (node (lf 1581225) (lf 129756533358700) (lf 1581225) (lf 1581225)) (node (lf 1007643) (lf 936856480001851452) (lf 1007643) (lf 1007643)) (lf 1711436585663037500) (lf 7084306415907579953182)))) (node (node (node (node (lf 1597575) (lf 9150395795362336374814) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785684) (lf 1004407181917274154) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778319) (lf 134153572876356) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 13892837519) (lf 7822230229749414133804) (lf 13892837519) (lf 13892837519)) (node (lf 175926223028284) (lf 1071944681640542220) (lf 175926223028284) (lf 175926223028284)) (lf 1908841) (lf 3408207)) (node (node (lf 156134677889036) (lf 8265042170506912530496) (lf 156134677889036) (lf 156134677889036)) (node (lf 1053955576127045770) (lf 936849887495585812) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507192090831) (lf 774708756708950046)) (node (node (lf 1400875) (lf 9298276037806919712880) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 93469494558756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543) (lf 1135012667535679552))) (node (node (node (lf 13221601413) (lf 8265096195010743402526) (lf 13221601413) (lf 13221601413)) (node (lf 170428463464486) (lf 1071979319612260414) (lf 170428463464486) (lf 170428463464486)) (lf 1013431976714764448) (lf 3440925)) (node (node (lf 14027071625) (lf 9150485875051465343020) (lf 14027071625) (lf 14027071625)) (node (lf 1613893) (lf 855785093665898508) (lf 1613893) (lf 1613893)) (lf 136904835899561) (lf 3359067)) (node (node (lf 123708011454623) (lf 8855446067257749012544) (lf 123708011454623) (lf 123708011454623)) (node (lf 100949364644900102929465414) (lf 101166211137574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657386792662171752) (lf 1134996726899245086)) (node (node (lf 11611234469) (lf 950367282910494732) (lf 11611234469) (lf 11611234469)) (node (lf 2023647) (lf 936849888703545382) (lf 2023647) (lf 2023647)) (lf 136905641238713) (lf 1144027568137027662))) (node (node (node (lf 4899020807) (lf 7084324435803647606824) (lf 4899020807) (lf 4899020807)) (node (lf 16845889707) (lf 7674476113383164837896) (lf 16845889707) (lf 16845889707)) (lf 1925315) (lf 3440943)) (node (node (lf 5704687637) (lf 9371954890327439704108) (lf 5704687637) (lf 5704687637)) (node (lf 98531217785703672605851654) (lf 8707908114877520871436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726059) (lf 3309933)) (node (node (lf 99517413531813) (lf 8855446071655795523656) (lf 99517413531813) (lf 99517413531813)) (node (lf 62127843434569) (lf 1507488) (lf 62127843434569) (lf 62127843434569)) (lf 2007157) (lf 954857689941966892)) (node (node (lf 7449600039) (lf 116008409333780) (lf 7449600039) (lf 7449600039)) (node (lf 15101272277) (lf 8707908131370195288106) (lf 15101272277) (lf 15101272277)) (lf 17114816747) (lf 1135030264486920288))) (node (node (node (lf 13624270987) (lf 9298023796645367906344) (lf 13624270987) (lf 13624270987)) (node (lf 4362592287) (lf 9127297032) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 3440961)) (node (node (lf 18791202824) (lf 7822347327737772490804) (lf 18791202824) (lf 18791202824)) (node (lf 99135754527527676485877768) (lf 129751902421006) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104396091565) (lf 3187075)) (node (node (lf 57727112241189) (lf 8855446078252865290324) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670280) (lf 1071971071261786192) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 139104933028069) (lf 900827140743299136)) (node (node (lf 131954281644200) (lf 1826976) (lf 131954281644200) (lf 131954281644200)) (node (lf 2056413) (lf 1062963868517138492) (lf 2056413) (lf 2056413)) (lf 139105000063196) (lf 8855193846986918133790)))) (node (node (node (node (lf 1335443) (lf 7822284265248361283614) (lf 1335443) (lf 1335443)) (node (lf 99517816152213) (lf 116011631575108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827023) (lf 129756331606096) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 1171597) (lf 9371756731943835041836) (lf 1171597) (lf 1171597)) (node (lf 21475369020) (lf 738667308729532428) (lf 21475369020) (lf 21475369020)) (lf 66528037642341) (lf 3539279)) (node (node (lf 1288081172555055118) (lf 9371846814931498893376) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 7315480589) (lf 9932603412) (lf 7315480589) (lf 7315480589)) (lf 140203773485263) (lf 878307491057238046)) (node (node (lf 1053936882281627786) (lf 122607895642120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 974931) (lf 1098979475154960420) (lf 974931) (lf 974931)) (lf 16712130803) (lf 1144021520621748288))) (node (node (node (lf 1105927) (lf 9371900839435329765406) (lf 1105927) (lf 1105927)) (node (lf 170432221659174) (lf 14161576004) (lf 170432221659174) (lf 170432221659174)) (lf 942181) (lf 3408159)) (node (node (lf 1204243) (lf 8855364991469339918380) (lf 1204243) (lf 1204243)) (node (lf 117111478853765) (lf 936825693676208140) (lf 117111478853765) (lf 117111478853765)) (lf 132506789159081) (lf 3375457)) (node (node (lf 319523) (lf 9150666030031676768320) (lf 319523) (lf 319523)) (node (lf 100949364644899552838074382) (lf 11141382182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192107241) (lf 878296496611885096)) (node (node (lf 130303739125925) (lf 1062972117002059788) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002143725928598) (lf 8781505954281794551846) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9187586568371679461560) (lf 1008922877850550356))) (node (node (node (lf 11342520455) (lf 8855211866882985787432) (lf 11342520455) (lf 11342520455)) (node (lf 137451705548954) (lf 936836692550746120) (lf 137451705548954) (lf 137451705548954)) (lf 7315726437) (lf 3277107)) (node (node (lf 98966046916740) (lf 9298276000423524368428) (lf 98966046916740) (lf 98966046916740)) (node (lf 15503843527) (lf 7010429358823966933006) (lf 15503843527) (lf 15503843527)) (lf 16846250155) (lf 3457393)) (node (node (lf 8412526040113757855906) (lf 9372062992111659581512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7584096337) (lf 129753110380604) (lf 7584096337) (lf 7584096337)) (lf 68727597867093) (lf 1080971124496269356)) (node (node (lf 1360147564766511142) (lf 122606956314666) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 16711950553) (lf 11945869362) (lf 16711950553) (lf 16711950553)) (lf 2072701) (lf 1144037463741677664))) (node (node (node (lf 3020005387) (lf 8855364989270316662824) (lf 3020005387) (lf 3020005387)) (node (lf 69823350956063) (lf 134149546344456) (lf 69823350956063) (lf 69823350956063)) (lf 15369543845) (lf 3547567)) (node (node (lf 221195) (lf 9150539922645040398388) (lf 221195) (lf 221195)) (node (lf 8560262142083443769540) (lf 882793497827508244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080994218402152620) (lf 3416479)) (node (node (lf 1333122667058085896) (lf 9150666041026793046100) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1990867) (lf 1071984265401319528) (lf 1990867) (lf 1990867)) (lf 136905641205941) (lf 954868679756505152)) (node (node (lf 1089970077883973778) (lf 936838888017231908) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728715) (lf 15838576700) (lf 1728715) (lf 1728715)) (lf 14093884496544902529118) (lf 7379472335485979164702))))) (node (node (node (node (node (lf 1106053) (lf 9150359766565317345310) (lf 1106053) (lf 1106053)) (node (lf 29140480991253) (lf 1071979317867429924) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056347) (lf 134153170223166) (lf 2056347) (lf 2056347)) (lf 1148555360443678942)) (node (node (lf 1171471) (lf 9371954888128416448552) (lf 1171471) (lf 1171471)) (node (lf 12953575583) (lf 765699906978791436) (lf 12953575583) (lf 12953575583)) (lf 16577798375) (lf 3408201)) (node (node (lf 1269899) (lf 9371954894725486215220) (lf 1269899) (lf 1269899)) (node (lf 8560262142083443753096) (lf 10738630676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826572574799) (lf 3383707)) (node (node (lf 12416524453) (lf 9372081013107238862932) (lf 12416524453) (lf 12416524453)) (node (lf 12544182333624451366932) (lf 15973220462) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 134705544077493) (lf 1008913531800387648))) (node (node (node (lf 2483134469) (lf 9371810767442782191646) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 116011630624828) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401457315920) (lf 134156257230956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408153)) (node (node (lf 14027071631) (lf 8855301941074556616748) (lf 14027071631) (lf 14027071631)) (node (lf 106115624272032) (lf 90169349013516) (lf 106115624272032) (lf 106115624272032)) (lf 66527500509225) (lf 3490133)) (node (node (lf 8191075032088930599054) (lf 9298086860234290741312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1495254455284219972) (lf 765702107344224292) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 1144046262788374734) (lf 1008893184392323102)) (node (node (lf 33538124898317) (lf 950349690724188172) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777863) (lf 1062939679261163556) (lf 1777863) (lf 1777863)) (lf 1144050661371822310) (lf 1117002671837872200))) (node (node (node (lf 10134560903) (lf 9150666011339979096094) (lf 10134560903) (lf 10134560903)) (node (lf 105565532881064) (lf 1099008065611399276) (lf 105565532881064) (lf 105565532881064)) (lf 1990885) (lf 3178789)) (node (node (lf 12013723795) (lf 8855392013067104190508) (lf 12013723795) (lf 12013723795)) (node (lf 1026930679425286276) (lf 8707718963693170966540) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 1400995) (lf 9372081002112122585152) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125265038) (lf 1044928582776586282) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175177961) (lf 1116999921246863400)) (node (node (lf 1062944631225090188) (lf 1004392886386851854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729173) (lf 1062942977796046890) (lf 729173) (lf 729173)) (lf 8523833459) (lf 1135023667417153620))) (node (node (node (lf 900812293645844612) (lf 8264952085320225423400) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8389140541) (lf 7231889363602151653384) (lf 8389140541) (lf 8389140541)) (lf 7852564549) (lf 3424567)) (node (node (lf 10671546515) (lf 8265006135112823734324) (lf 10671546515) (lf 10671546515)) (node (lf 57729259986953) (lf 747675607495917582) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930605) (lf 3375481)) (node (node (lf 319495) (lf 9298113889528636407886) (lf 319495) (lf 319495)) (node (lf 132506252353743) (lf 1098982773421408318) (lf 132506252353743) (lf 132506252353743)) (lf 112434676543674628493180980) (lf 864790088998453300)) (node (node (lf 1581229) (lf 116011631378500) (lf 1581229) (lf 1581229)) (node (lf 679963) (lf 15570763880) (lf 679963) (lf 679963)) (lf 1711436586065756268) (lf 1144050657881211000)))) (node (node (node (node (lf 1597573) (lf 7822230222052832739358) (lf 1597573) (lf 1597573)) (node (lf 64325524299813) (lf 1071979318001647654) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353237) (lf 8781713136357328388164) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 13892706443) (lf 9372062974519473537064) (lf 13892706443) (lf 13892706443)) (node (lf 139650863194270) (lf 882793497290637324) (lf 139650863194270) (lf 139650863194270)) (lf 16577781927) (lf 3391821)) (node (node (lf 4093812749) (lf 9372080995515052818484) (lf 4093812749) (lf 4093812749)) (node (lf 614411) (lf 828760197903564820) (lf 614411) (lf 614411)) (lf 8523735143) (lf 3506559)) (node (node (lf 12416524425) (lf 9298276029010826690656) (lf 12416524425) (lf 12416524425)) (node (lf 9003002018649834406084) (lf 765702100633337892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828) (lf 1116999922857476160))) (node (node (node (lf 13221568645) (lf 9298059819944828796958) (lf 13221568645) (lf 13221568645)) (node (lf 1098979476296319124) (lf 134154579509308) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709622460577) (lf 3522841)) (node (node (lf 1319053) (lf 7600959372857044434988) (lf 1319053) (lf 1319053)) (node (lf 1614019) (lf 8560054939110678544396) (lf 1614019) (lf 1614019)) (lf 136904835915945) (lf 3473751)) (node (node (lf 8191210140077751713934) (lf 9150539929242110165056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1495254455284170764) (lf 1062939682751217700) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 62129856946281) (lf 1080950779504255006)) (node (node (lf 59927477723173) (lf 116007872462860) (lf 59927477723173) (lf 59927477723173)) (node (lf 2023635) (lf 127554355527716) (lf 2023635) (lf 2023635)) (lf 13872496543863466164312) (lf 1008919579315667022))) (node (node (node (lf 13356032135) (lf 9372062969021915398174) (lf 13356032135) (lf 13356032135)) (node (lf 1116998273120764072) (lf 16376291444) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1990887) (lf 3326245)) (node (node (lf 172037) (lf 8855446056262632734764) (lf 172037) (lf 172037)) (node (lf 5302198343) (lf 8560226075896518934540) (lf 5302198343) (lf 5302198343)) (lf 16040960235) (lf 3309923)) (node (node (lf 88253503491431971867082756) (lf 8855392028460266979400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6510223439) (lf 12349341756) (lf 6510223439) (lf 6510223439)) (lf 7852679219) (lf 878307491996762156)) (node (node (lf 7449600043) (lf 14966439950) (lf 7449600043) (lf 7449600043)) (node (lf 8120901705) (lf 8560226092389193351210) (lf 8120901705) (lf 8120901705)) (lf 16980599019) (lf 1117015863829921888))) (node (node (node (lf 13624254603) (lf 8265006128515753967656) (lf 13624254603) (lf 13624254603)) (node (lf 11658900736126696718380) (lf 936823494652952584) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 15638241477) (lf 3350935)) (node (node (lf 153937533632520) (lf 9371810779537410097204) (lf 153937533632520) (lf 153937533632520)) (node (lf 57729796874249) (lf 9529950222) (lf 57729796874249) (lf 57729796874249)) (lf 139104396091627) (lf 3473785)) (node (node (lf 126455045701766) (lf 9298239990318203011150) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206729) (lf 13154648132) (lf 15101206729) (lf 15101206729)) (lf 139104664576213) (lf 1008913530995081268)) (node (node (lf 16174817449) (lf 130852622024787) (lf 16174817449) (lf 16174817449)) (node (lf 12765696389844098957338) (lf 1044942872669356092) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 1139548161054703836) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204363) (lf 9297969747952281223198) (lf 1204363) (lf 1204363)) (node (lf 101716973740197) (lf 1071979318270083114) (lf 101716973740197) (lf 101716973740197)) (node (lf 1040479) (lf 8707908152260916215888) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 927828394254614662) (lf 8264952087519248678956) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 175926223028284) (lf 1098966279404814348) (lf 175926223028284) (lf 175926223028284)) (lf 66528037642343) (lf 3440975)) (node (node (lf 1279055281267048460) (lf 8855337980866691924032) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 7315529803) (lf 1098979474081218580) (lf 7315529803) (lf 7315529803)) (lf 140203907735783) (lf 774706001822973982)) (node (node (lf 10994736873683535806474) (lf 9372063014101892137072) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003002017000365523092) (lf 828760198977306660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079) (lf 1135014321366990912))) (node (node (node (lf 11074183301) (lf 8855392005370522796062) (lf 11074183301) (lf 11074183301)) (node (lf 1396180759832051750) (lf 14966833214) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 1013431976714698912) (lf 3490077)) (node (node (lf 1712265) (lf 9298059827641410191404) (lf 1712265) (lf 1712265)) (node (lf 5704851525) (lf 12349177868) (lf 5704851525) (lf 5704851525)) (lf 128108474212521) (lf 3391835)) (node (node (lf 15101075617) (lf 9150593972437638709312) (lf 15101075617) (lf 15101075617)) (node (lf 100948774286038799349235726) (lf 91270203015206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657386792662171728) (lf 1135014319085289502)) (node (node (lf 11611234445) (lf 950373879980359692) (lf 11611234445) (lf 11611234445)) (node (lf 2023623) (lf 12349390886) (lf 2023623) (lf 2023623)) (lf 1121531563521933528) (lf 1008922871206674467))) (node (node (node (lf 2751537157) (lf 7379472340983537303592) (lf 2751537157) (lf 2751537157)) (node (lf 104465551409306) (lf 76974940848136) (lf 104465551409306) (lf 104465551409306)) (lf 1925283) (lf 3457327)) (node (node (lf 5704687637) (lf 9150666019036560490540) (lf 5704687637) (lf 5704687637)) (node (lf 13893181639) (lf 127552744914956) (lf 13893181639) (lf 13893181639)) (lf 16846282987) (lf 3285391)) (node (node (lf 99517145063557) (lf 9298239987019668127816) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192783) (lf 107762877497404) (lf 62128917192783) (lf 62128917192783)) (lf 68727597867123) (lf 954870334929666092)) (node (node (lf 7449403407) (lf 1062965520469164052) (lf 7449403407) (lf 7449403407)) (node (lf 14564368585) (lf 127554758180906) (lf 14564368585) (lf 14564368585)) (lf 2089211) (lf 1144037459110920227))) (node (node (node (lf 11476885643) (lf 9371810772940340330536) (lf 11476885643) (lf 11476885643)) (node (lf 8523358271) (lf 8707745983091911983112) (lf 8523358271) (lf 8523358271)) (lf 15906676901) (lf 3473729)) (node (node (lf 1269787) (lf 9298086853637220974644) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485861384) (lf 130851414065166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104127590573) (lf 3219847)) (node (node (lf 57727112241161) (lf 9150593983432754987092) (lf 57727112241161) (lf 57727112241161)) (node (lf 696403) (lf 1098992669026058320) (lf 696403) (lf 696403)) (lf 139104933028053) (lf 927848738507571264)) (node (node (lf 1466419) (lf 122607895871524) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 13959299132) (lf 1810587) (lf 1810587)) (lf 1139548161054703836) (lf 9150341752166807830558)))) (node (node (node (node (lf 1597587) (lf 8265006123018195828766) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 127558315606120) (lf 134702322573477) (lf 134702322573477)) (node (lf 2089183) (lf 130855843250256) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 10805698697) (lf 7379562415175108132908) (lf 10805698697) (lf 10805698697)) (node (lf 12953575609) (lf 7010501415318493364236) (lf 12953575609) (lf 12953575609)) (lf 66527500738601) (lf 3375445)) (node (node (lf 1288081174635470874) (lf 7822347334334842257472) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 7315529797) (lf 7674728321559367811092) (lf 7315529797) (lf 7315529797)) (lf 140203773452495) (lf 900827138461597726)) (node (node (lf 1417261) (lf 1004380791624548364) (lf 1417261) (lf 1417261)) (node (lf 974919) (lf 12349374500) (lf 974919) (lf 974919)) (lf 17114800375) (lf 927851487487967304))) (node (node (node (lf 1006706695) (lf 8855446048566051340318) (lf 1006706695) (lf 1006706695)) (node (lf 106115288703145) (lf 13959323728) (lf 106115288703145) (lf 106115288703145)) (lf 942187) (lf 3440927)) (node (node (lf 3422724115) (lf 9150512896649229615148) (lf 3422724115) (lf 3422724115)) (node (lf 125907571875973) (lf 1044912086343712780) (lf 125907571875973) (lf 125907571875973)) (lf 136904835670185) (lf 3408225)) (node (node (lf 352291) (lf 9298239982621621616704) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 101166479573034) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107217) (lf 864783498371137576)) (node (node (lf 130303739125901) (lf 1071979316256817164) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 114360350015526) (lf 1777753) (lf 1777753)) (lf 1121531562716496056) (lf 1080980471888609364))) (node (node (node (lf 13490004103) (lf 9150359772062875484200) (lf 13490004103) (lf 13490004103)) (node (lf 137450900242586) (lf 1044923083607834632) (lf 137450900242586) (lf 137450900242586)) (lf 7852597349) (lf 3309875)) (node (node (lf 116558232961156) (lf 9372062976718496792620) (lf 116558232961156) (lf 116558232961156)) (node (lf 13893165191) (lf 738678309348737038) (lf 13893165191) (lf 13893165191)) (lf 15772246187) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 9372081006510169096264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192777) (lf 130852622024764) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867061) (lf 1135001675037114412)) (node (node (lf 1360147564766478350) (lf 97867272970290) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 16711885001) (lf 134152767569980) (lf 16711885001) (lf 16711885001)) (lf 68727732084845) (lf 1117024662070427760))) (node (node (node (lf 106507) (lf 8265096200508301541416) (lf 106507) (lf 106507)) (node (lf 516127) (lf 639588116927201292) (lf 516127) (lf 516127)) (lf 7449944167) (lf 3178821)) (node (node (lf 10671579283) (lf 9298113875234985246772) (lf 10671579283) (lf 10671579283)) (node (lf 7969930299079227113608) (lf 936836693356052500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135039063399415980) (lf 3441021)) (node (node (lf 11342766245) (lf 9298239993616737894484) (lf 11342766245) (lf 11342766245)) (node (lf 1728659) (lf 15570567272) (lf 1728659) (lf 1728659)) (lf 136905641074869) (lf 954870336271843392)) (node (node (lf 1482805) (lf 950373881590972452) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 15972810812) (lf 2056403) (lf 2056403)) (lf 14093884496544902398014) (lf 7600833264370896437278))))) (node (node (node (node (node (lf 1138821) (lf 9297933719155262193694) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 14966620196) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 8560226106682844512324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1148555360443547838)) (node (node (lf 2080497675) (lf 9298239969427482083368) (lf 2080497675) (lf 2080497675)) (node (lf 17114341567) (lf 101165808320524) (lf 17114341567) (lf 17114341567)) (lf 15638257863) (lf 3424585)) (node (node (lf 1812111373) (lf 9298239976024551850036) (lf 1812111373) (lf 1812111373)) (node (lf 1663051) (lf 828752501322055700) (lf 1663051) (lf 1663051)) (lf 8523751535) (lf 3408255)) (node (node (lf 11342749833) (lf 9150666047623862812768) (lf 11342749833) (lf 11342749833)) (node (lf 12544308436063486623764) (lf 16375873652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9298276040563618513108) (lf 1080969471201902627))) (node (node (node (lf 4630814725) (lf 7822320294045380313118) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 129756532932668) (lf 134702322458773) (lf 134702322458773)) (node (lf 193520556818520) (lf 134156391448686) (lf 193520556818520) (lf 193520556818520)) (lf 3424537)) (node (node (lf 1712271) (lf 9150449846254446313516) (lf 1712271) (lf 1712271)) (node (lf 565315) (lf 747674507984289804) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 3539285)) (node (node (lf 8191210140627843104918) (lf 9371873836529263165504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495239061718728716) (lf 90170691387428) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 1144046262788341966) (lf 1008893184392585246)) (node (node (lf 59927477723179) (lf 1004392886252634124) (lf 59927477723179) (lf 59927477723179)) (node (lf 2023641) (lf 11006345252) (lf 2023641) (lf 2023641)) (lf 2039929) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 9298239963929923944478) (lf 11208302727) (lf 11208302727)) (node (lf 136352328261812) (lf 15839518828) (lf 136352328261812) (lf 136352328261812)) (lf 1876163) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 9150539918246993887276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670170696942895236) (lf 104463000387596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150666052579047833768) (lf 3539297)) (node (node (lf 1466531) (lf 8265069196502723313736) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 1062942981286101034) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175177937) (lf 864785690750451747)) (node (node (lf 4228210727) (lf 1004393985898496014) (lf 4228210727) (lf 4228210727)) (node (lf 6510288969) (lf 1071950177185005610) (lf 6510288969) (lf 6510288969)) (lf 8523833451) (lf 1144030866671910996))) (node (node (node (lf 9597722763) (lf 7379562412976084877352) (lf 9597722763) (lf 9597722763)) (node (lf 4094074925) (lf 7674611221371986198536) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 3506487)) (node (node (lf 10671546503) (lf 8855301945472603127860) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874309) (lf 765690006005432334) (lf 57729796874309) (lf 57729796874309)) (lf 7584194605) (lf 3408249)) (node (node (lf 92370185240710) (lf 9371900865823608832078) (lf 92370185240710) (lf 92370185240710)) (node (lf 15101206735) (lf 12751994942) (lf 15101206735) (lf 15101206735)) (lf 139104933028083) (lf 878307492533633076)) (node (node (lf 16174817453) (lf 114359947386960) (lf 16174817453) (lf 16174817453)) (node (lf 1007691) (lf 15839199340) (lf 1007691) (lf 1007691)) (lf 1711436586065756220) (lf 1144052856904466556)))) (node (node (node (node (lf 1138823) (lf 8264952079822667284510) (lf 1138823) (lf 1138823)) (node (lf 64325524299797) (lf 14966636582) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553499295956) (lf 129755526299716) (lf 138553499295956) (lf 138553499295956)) (lf 3162371)) (node (node (lf 10671480967) (lf 7084360466799689891884) (lf 10671480967) (lf 10671480967)) (node (lf 1581121) (lf 936836692819181580) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 3457357)) (node (node (lf 156132396138508) (lf 7600959383852160712768) (lf 156132396138508) (lf 156132396138508)) (node (lf 15772278987) (lf 97866467393556) (lf 15772278987) (lf 15772278987)) (lf 8523735119) (lf 3539327)) (node (node (lf 15637881001) (lf 9372063005305799114848) (lf 15637881001) (lf 15637881001)) (node (lf 8117540287063797563540) (lf 7674611236765148987428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298262528114529304756) (lf 1135012667535654947))) (node (node (node (lf 10000375941) (lf 9371846796239801221150) (lf 10000375941) (lf 10000375941)) (node (lf 1098977826827436180) (lf 1728572) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1013431976714764496) (lf 3375389)) (node (node (lf 1712269) (lf 7822320301741961707564) (lf 1712269) (lf 1712269)) (node (lf 1630403) (lf 8707628891700623392780) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3490135)) (node (node (lf 12953329823) (lf 9298113881832055013440) (lf 12953329823) (lf 12953329823)) (node (lf 1695823) (lf 1071946882005975076) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 1080971123556745246)) (node (node (lf 59926403915789) (lf 122604942229516) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728663) (lf 129753378816036) (lf 1728663) (lf 1728663)) (lf 1693419988264484952) (lf 1117005970372755534))) (node (node (node (lf 7305658333200028598407) (lf 9372080983420424912926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819259563) (lf 630578718649188360) (lf 12819259563) (lf 12819259563)) (lf 1892547) (lf 3424553)) (node (node (lf 434197) (lf 9150593961442522431532) (lf 434197) (lf 434197)) (node (lf 6912811079) (lf 8707800028486463782924) (lf 6912811079) (lf 6912811079)) (lf 16846266603) (lf 3342691)) (node (node (lf 88255274378863047984037892) (lf 9298113886230101524552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583965263) (lf 114361558630480) (lf 7583965263) (lf 7583965263)) (lf 16443662515) (lf 900814494413422636)) (node (node (lf 7449436175) (lf 87970863013908) (lf 7449436175) (lf 7449436175)) (node (lf 729161) (lf 8707800044979138199594) (lf 729161) (lf 729161)) (lf 2072827) (lf 1117015865977405536))) (node (node (node (lf 10403045515) (lf 8855301938875533361192) (lf 10403045515) (lf 10403045515)) (node (lf 1564735) (lf 1044909887320457224) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 3375425)) (node (node (lf 18791202836) (lf 8855337974269622157364) (lf 18791202836) (lf 18791202836)) (node (lf 99135754527527676485877828) (lf 8781505941087655018510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127639725) (lf 3506553)) (node (node (lf 1384489) (lf 9372026966613175435342) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 1044949473497514064) (lf 16174948553) (lf 16174948553)) (lf 139104664576181) (lf 1116991674574110772)) (node (node (lf 1974441) (lf 134151156957267) (lf 1974441) (lf 1974441)) (node (lf 1810643) (lf 13153894460) (lf 1810643) (lf 1810643)) (lf 139105000128748) (lf 7822176178857304195102)))) (node (node (node (node (lf 1335435) (lf 7379562407478526738462) (lf 1335435) (lf 1335435)) (node (lf 101716973740181) (lf 14161362986) (lf 101716973740181) (lf 101716973740181)) (node (lf 778271) (lf 127557308317776) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 9597722761) (lf 9150395803058917769260) (lf 9597722761) (lf 9597722761)) (node (lf 175926223028284) (lf 10738565132) (lf 175926223028284) (lf 175926223028284)) (lf 66527500755017) (lf 3457359)) (node (node (lf 156134677839884) (lf 9150485886046581620800) (lf 156134677839884) (lf 156134677839884)) (node (lf 7315480645) (lf 12349243412) (lf 7315480645) (lf 7315480645)) (lf 132507192058063) (lf 878296495940796446)) (node (node (lf 11611234443) (lf 9372081028500401651824) (lf 11611234443) (lf 11611234443)) (node (lf 729159) (lf 97867541135396) (lf 729159) (lf 729159)) (lf 991351) (lf 1144019866924613667))) (node (node (node (lf 13221666949) (lf 9150539910550412492830) (lf 13221666949) (lf 13221666949)) (node (lf 170432221659186) (lf 1062965523690389572) (lf 170432221659186) (lf 170432221659186)) (lf 1013431976446263456) (lf 3522845)) (node (node (lf 1712289) (lf 9371846803936382615596) (lf 1712289) (lf 1712289)) (node (lf 97926681115941660810297348) (lf 855760899175579660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905372803273) (lf 3440987)) (node (node (lf 123158188531870) (lf 9298167925027583557696) (lf 123158188531870) (lf 123158188531870)) (node (lf 100949364644900102929465358) (lf 936839992696242214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657386792662138960) (lf 1144021518340046878)) (node (node (lf 15906218155) (lf 1004417075508805644) (lf 15906218155) (lf 15906218155)) (node (lf 1630359) (lf 882796790993616934) (lf 1630359) (lf 1630359)) (lf 1121531563521933496) (lf 1008922875703066708))) (node (node (node (lf 4899282953) (lf 7822194198753371848744) (lf 4899282953) (lf 4899282953)) (node (lf 137451705614506) (lf 738678308946083848) (lf 137451705614506) (lf 137451705614506)) (lf 1990851) (lf 3162419)) (node (node (lf 117110136283283) (lf 9298239971626505338924) (lf 117110136283283) (lf 117110136283283)) (node (lf 15503794375) (lf 129751768203276) (lf 15503794375) (lf 15503794375)) (lf 16040943819) (lf 3375473)) (node (node (lf 99517413499013) (lf 9372026963314640552008) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223433) (lf 114359947362364) (lf 6510223433) (lf 6510223433)) (lf 68727329415221) (lf 1008900885470511148)) (node (node (lf 7449600015) (lf 1098994317488193556) (lf 7449600015) (lf 7449600015)) (node (lf 16711885013) (lf 129753781469226) (lf 16711885013) (lf 16711885013)) (lf 2056435) (lf 1144037461594194016))) (node (node (node (lf 13624500363) (lf 9150485872852442087464) (lf 13624500363) (lf 13624500363)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (lf 16443547845) (lf 3506497)) (node (node (lf 253979) (lf 8265096207105371308084) (lf 253979) (lf 253979)) (node (lf 114912455614661) (lf 765699907515662356) (lf 114912455614661) (lf 114912455614661)) (lf 1135039063399416036) (lf 3375485)) (node (node (lf 57727112224777) (lf 9298167936022699835476) (lf 57727112224777) (lf 57727112224777)) (node (lf 1745107) (lf 13959954512) (lf 1745107) (lf 1745107)) (lf 139104933028021) (lf 954868679756480547)) (node (node (lf 11289920812058490978322) (lf 122606552842276) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056415) (lf 1062977062656868412) (lf 2056415) (lf 2056415)) (lf 139104597410012) (lf 6641602572536254922782)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855301933377975222302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 129756533555308) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826975) (lf 134154378182736) (lf 1826975) (lf 1826975)) (lf 3211529)) (node (node (lf 1171593) (lf 7600923344060025405484) (lf 1171593) (lf 1171593)) (node (lf 106115691389089) (lf 7674584201973245181964) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642313) (lf 3391829)) (node (node (lf 1288081174635470862) (lf 8265069192104676802624) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5436383245) (lf 107762072190996) (lf 5436383245) (lf 5436383245)) (lf 9372026984762366017742) (lf 927848736225869854)) (node (node (lf 33538124898341) (lf 950340894631034892) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856315781190) (lf 882795691481989156) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 16712130791) (lf 954873085252239432))) (node (node (node (lf 2617319431) (lf 9150593953745941037086) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184565) (lf 15570108499) (lf 136902151184565) (lf 136902151184565)) (lf 106994141370981130044981282) (lf 3473695)) (node (node (lf 10134659219) (lf 9298086849239174463532) (lf 10134659219) (lf 10134659219)) (node (lf 125908377182341) (lf 1062926485121630220) (lf 125908377182341) (lf 125908377182341)) (lf 9150666052579048063176) (lf 3440993)) (node (node (lf 417827) (lf 9372026958916594040896) (lf 417827) (lf 417827)) (node (lf 8781650092566125297862) (lf 93469226270762) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194349) (lf 927848736896958504)) (node (node (lf 11611185293) (lf 1098994316951322636) (lf 11611185293) (lf 11611185293)) (node (lf 6510288981) (lf 12349423658) (lf 6510288981) (lf 6510288981)) (lf 1121530463204868280) (lf 1117009266760155220))) (node (node (node (lf 11342520453) (lf 9297933724652820332584) (lf 11342520453) (lf 11342520453)) (node (lf 1126004372394033306) (lf 10738532360) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 7047258149) (lf 3326259)) (node (node (lf 116560313360530) (lf 9372080991117006307372) (lf 116560313360530) (lf 116560313360530)) (node (lf 8486430125394151096454) (lf 87970460172302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 3506545)) (node (node (lf 8412526037914533249156) (lf 8265096221399022469198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123709085573321) (lf 134151156957244) (lf 123709085573321) (lf 123709085573321)) (lf 66528305913909) (lf 1135014320024813612)) (node (node (lf 12953428137) (lf 14966784160) (lf 12953428137) (lf 12953428137)) (node (lf 778315) (lf 1507388) (lf 778315) (lf 778315)) (lf 68727732084797) (lf 1135039060579942512))) (node (node (node (lf 106501) (lf 9298113868637915480104) (lf 106501) (lf 106501)) (node (lf 1040447) (lf 720657313635139596) (lf 1040447) (lf 1040447)) (lf 7047274535) (lf 3195205)) (node (node (lf 10671579275) (lf 8855446060660679245876) (lf 10671579275) (lf 10671579275)) (node (lf 8560226109437932765320) (lf 1062937482922655764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135037413930598572) (lf 3506557)) (node (node (lf 12416524455) (lf 9372026969911710318676) (lf 12416524455) (lf 12416524455)) (node (lf 1744981) (lf 1071986464424575084) (lf 1744981) (lf 1744981)) (lf 139104664461525) (lf 1008911876090232867)) (node (node (lf 33538661834789) (lf 1004417077119418404) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728667) (lf 16375513148) (lf 1728667) (lf 1728667)) (lf 14093884496544365527102) (lf 7822194193255813709854))))) (node (node (node (node (node (lf 1204357) (lf 9371720695450234617886) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 122607895887910) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305045) (lf 114362363281476) (lf 15101305045) (lf 15101305045)) (lf 1148555359906676926)) (node (node (lf 5301854223) (lf 9372026945722454507560) (lf 5301854223) (lf 5301854223)) (node (lf 140200686117023) (lf 87970325954572) (lf 140200686117023) (lf 140200686117023)) (lf 15638257831) (lf 3457353)) (node (node (lf 4093861909) (lf 9372026952319524274228) (lf 4093861909) (lf 4093861909)) (node (lf 647243) (lf 7674584206371291693076) (lf 647243) (lf 647243)) (lf 7584211023) (lf 3441023)) (node (node (lf 15637749925) (lf 9298240000213807661152) (lf 15637749925) (lf 15637749925)) (node (lf 12544308434414017740820) (lf 747687702123823140) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9298276040563618513076) (lf 1080969474624847936))) (node (node (node (lf 10000343173) (lf 8855337962174994251806) (lf 10000343173) (lf 10000343173)) (node (lf 828761849185206420) (lf 129757338239036) (lf 828761849185206420) (lf 828761849185206420)) (lf 123709890961569) (lf 3473689)) (node (node (lf 1155209) (lf 9298023798844391161900) (lf 1155209) (lf 1155209)) (node (lf 581699) (lf 765688906493804556) (lf 581699) (lf 581699)) (lf 136905372803303) (lf 3359063)) (node (node (lf 8191210140627843104910) (lf 8265096213702441074752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1495254455284219916) (lf 936838893184614436) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 1144045712696983758) (lf 1008913529518686238)) (node (node (lf 59926403964941) (lf 1004393985764278284) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777815) (lf 114360215797796) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312) (lf 1144024269602144328))) (node (node (node (lf 11208351879) (lf 9372026940224896368670) (lf 11208351879) (lf 11208351879)) (node (lf 136351858458792) (lf 15972810835) (lf 136351858458792) (lf 136351858458792)) (lf 1876131) (lf 3260709)) (node (node (lf 1220629) (lf 9298113870836938735660) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 7674728317161321299980) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9150666052578913616040) (lf 3162467)) (node (node (lf 1351717) (lf 8855365006862502707272) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 1098971778305130538) (lf 1712209) (lf 1712209)) (lf 16175145169) (lf 864785697394393132)) (node (node (lf 2886000655) (lf 1004407180038225934) (lf 2886000655) (lf 2886000655)) (node (lf 8120967257) (lf 11408998442) (lf 8120967257) (lf 8120967257)) (lf 17114833147) (lf 1080987063388209187))) (node (node (node (lf 10403029131) (lf 7600923341861002149928) (lf 10403029131) (lf 10403029131)) (node (lf 8389107765) (lf 93467615510536) (lf 8389107765) (lf 8389107765)) (lf 15906709733) (lf 3522871)) (node (node (lf 86871553228934) (lf 9150449850652492824628) (lf 86871553228934) (lf 86871553228934)) (node (lf 44535120437257) (lf 882783596854083598) (lf 44535120437257) (lf 44535120437257)) (lf 8389500973) (lf 3424633)) (node (node (lf 126455112851618) (lf 8855446074954330406990) (lf 126455112851618) (lf 126455112851618)) (node (lf 16174948559) (lf 936856485370658884) (lf 16174948559) (lf 16174948559)) (lf 136905641320661) (lf 927848737702264884)) (node (node (lf 1974445) (lf 129753110380627) (lf 1974445) (lf 1974445)) (node (lf 614427) (lf 12751192124) (lf 614427) (lf 614427)) (lf 1711436586065690684) (lf 6346436652957855711262)))) (node (node (node (node (lf 1335431) (lf 8855247890182446678046) (lf 1335431) (lf 1335431)) (node (lf 64324987297813) (lf 122607895920682) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 130855037943876) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 13892706439) (lf 7379508371979579588652) (lf 13892706439) (lf 13892706439)) (node (lf 175926223028284) (lf 1044923083876270092) (lf 175926223028284) (lf 175926223028284)) (lf 9076870068535266164902) (lf 3359055)) (node (node (lf 156134677889044) (lf 7822320312737077985344) (lf 156134677889044) (lf 156134677889044)) (node (lf 13893197963) (lf 101165002358804) (lf 13893197963) (lf 13893197963)) (lf 140203907735787) (lf 774706000279396382)) (node (node (lf 15637749897) (lf 9372081019704308629600) (lf 15637749897) (lf 15637749897)) (node (lf 9003002018649834406036) (lf 8707628904894762926116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298276040562678857908) (lf 1135012670153392192))) (node (node (node (lf 11074117765) (lf 7822347315643144585246) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296204436) (lf 1826876) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8302034753247350751392) (lf 3391773)) (node (node (lf 1319049) (lf 8855337969871575646252) (lf 1319049) (lf 1319049)) (node (lf 1663171) (lf 93467883945996) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 3539287)) (node (node (lf 15100813471) (lf 9371900858127027437632) (lf 15100813471) (lf 15100813471)) (node (lf 61028331806735) (lf 11007164452) (lf 61028331806735) (lf 61028331806735)) (lf 13577312605488510992464) (lf 1116999920575774750)) (node (node (lf 59927477723149) (lf 1004407179904008204) (lf 59927477723149) (lf 59927477723149)) (node (lf 1827015) (lf 855785095410728998) (lf 1827015) (lf 1827015)) (lf 1693419988130267224) (lf 1135020368882270286))) (node (node (node (lf 1122313) (lf 6641602578033813061672) (lf 1122313) (lf 1122313)) (node (lf 12819194011) (lf 7231754255613330292744) (lf 12819194011) (lf 12819194011)) (lf 1990891) (lf 3244331)) (node (node (lf 696341) (lf 9298167914032467279916) (lf 696341) (lf 696341)) (node (lf 4899528711) (lf 114358605185036) (lf 4899528711) (lf 4899528711)) (lf 15906726091) (lf 3309929)) (node (node (lf 88255274414894044026257412) (lf 9371900862525073948744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750412361) (lf 129754721419372) (lf 53331750412361) (lf 53331750412361)) (lf 9224480056519836713138) (lf 900827139401121836)) (node (node (lf 4228177935) (lf 950349691261059092) (lf 4228177935) (lf 4228177935)) (node (lf 991321) (lf 114360618450986) (lf 991321) (lf 991321)) (lf 17114816755) (lf 1135030259721961539))) (node (node (node (lf 11476787339) (lf 9150449844055423057960) (lf 11476787339) (lf 11476787339)) (node (lf 532543) (lf 1062924286098374664) (lf 532543) (lf 532543)) (lf 16443613413) (lf 3408193)) (node (node (lf 153937533632520) (lf 9298059832039456702516) (lf 153937533632520) (lf 153937533632520)) (node (lf 99135754527523827993837576) (lf 114358739402766) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 139104396091621) (lf 3539321)) (node (node (lf 22542605918217) (lf 9372081009808703979598) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079633) (lf 1062963872007028816) (lf 16175079633) (lf 16175079633)) (lf 134706483601589) (lf 1144021519816441908)) (node (node (lf 1974465) (lf 1310803) (lf 1974465) (lf 1974465)) (node (lf 1810635) (lf 1044949469739221052) (lf 1810635) (lf 1810635)) (lf 139105000128732) (lf 8264898036627138740254)))) (node (node (node (node (lf 1597579) (lf 7600923336363444011038) (lf 1597579) (lf 1597579)) (node (lf 134702591025331) (lf 14966669354) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843423) (lf 8781713142954398154832) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 10805698701) (lf 9297969755648862617644) (lf 10805698701) (lf 10805698701)) (node (lf 21475369022) (lf 6272631652368769122316) (lf 21475369022) (lf 21475369022)) (lf 66527500754985) (lf 3490127)) (node (node (lf 1302559) (lf 9298059838636526469184) (lf 1302559) (lf 1302559)) (node (lf 5033730061) (lf 936830091722719252) (lf 5033730061) (lf 5033730061)) (lf 140203907735759) (lf 864780749256523806)) (node (node (lf 15772000427) (lf 9372081032898448162936) (lf 15772000427) (lf 15772000427)) (node (lf 974937) (lf 101166076100644) (lf 974937) (lf 974937)) (lf 1040503) (lf 1144019869408149568))) (node (node (node (lf 13221798021) (lf 9298113863140357341214) (lf 13221798021) (lf 13221798021)) (node (lf 170432221560870) (lf 1098994320709419076) (lf 170432221560870) (lf 170432221560870)) (lf 876645) (lf 3359007)) (node (node (lf 936836692953890952) (lf 7822347323339725979692) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 125908377215173) (lf 882782497342455820) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803241) (lf 3318163)) (node (node (lf 303139) (lf 9371954901322555981888) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 1044926383753330726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1657386792527921232) (lf 774711505823563816)) (node (node (lf 95119232770189) (lf 1062965519932293132) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023575) (lf 11140562982) (lf 2023575) (lf 2023575)) (lf 1121531563521802424) (lf 1008922871206674499))) (node (node (node (lf 9740205152082650513412) (lf 8264916056523206393896) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 137451705614490) (lf 765699906710355976) (lf 137451705614490) (lf 137451705614490)) (lf 8929278100447367282850) (lf 3227955)) (node (node (lf 117110136283269) (lf 9372026947921477763116) (lf 117110136283269) (lf 117110136283269)) (node (lf 13490512007) (lf 130851279847436) (lf 13490512007) (lf 13490512007)) (lf 16040943787) (lf 3441009)) (node (node (lf 6641602578041397330052) (lf 9298276015816687157320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7583965257) (lf 127554087092284) (lf 7583965257) (lf 7583965257)) (lf 68727597867109) (lf 1008913530458210348)) (node (node (lf 1360121175145234446) (lf 14161182740) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 15101272265) (lf 101167015624754) (lf 15101272265) (lf 15101272265)) (lf 2056427) (lf 1144037459110920259))) (node (node (node (lf 1155085) (lf 9298059825442386935848) (lf 1155085) (lf 1155085)) (node (lf 8523358271) (lf 129751499767816) (lf 8523358271) (lf 8523358271)) (lf 16443547813) (lf 3522881)) (node (node (lf 221203) (lf 8855392017465150701620) (lf 221203) (lf 221203)) (node (lf 128106595147973) (lf 87970862825492) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167084) (lf 3391869)) (node (node (lf 1333122667058085924) (lf 9371954912317672259668) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1728707) (lf 1062977066146562152) (lf 1728707) (lf 1728707)) (lf 136905641205973) (lf 954868685058244672)) (node (node (lf 16308936883) (lf 1004407181514620964) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 15570108476) (lf 1826971) (lf 1826971)) (lf 2089087) (lf 7084324430306089467934)))) (node (node (node (node (lf 872488965) (lf 9150449838557864919070) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 1728696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 129757942218856) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 14026924169) (lf 7822284272944942678060) (lf 14026924169) (lf 14026924169)) (node (lf 12953575585) (lf 8560027917512914272268) (lf 12953575585) (lf 12953575585)) (lf 66528037642281) (lf 3424597)) (node (node (lf 10551960982613777399822) (lf 8855365002464456196160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7315529741) (lf 114359142055956) (lf 7315529741) (lf 7315529741)) (lf 1144046262788374758) (lf 954852741804097566)) (node (node (lf 24741897609229) (lf 87970326142988) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777875) (lf 936838887815741476) (lf 1777875) (lf 1777875)) (lf 17114783987) (lf 1008916280780783688))) (node (node (node (lf 4764803079) (lf 9298167906335885885470) (lf 4764803079) (lf 4764803079)) (node (lf 136901614280873) (lf 15570108511) (lf 136901614280873) (lf 136901614280873)) (lf 1892581) (lf 3490079)) (node (node (lf 10403094675) (lf 9371873825534146887724) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276696404162) (lf 1071933684510588940) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9150666052579048063144) (lf 3473761)) (node (node (lf 1351843) (lf 9298276011418640646208) (lf 1351843) (lf 1351843)) (node (lf 8191291231262545068174) (lf 882798996190953514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194345) (lf 954870334661230632)) (node (node (lf 15906218149) (lf 14161117196) (lf 15906218149) (lf 15906218149)) (node (lf 5973385289) (lf 882798990016872490) (lf 5973385289) (lf 5973385289)) (lf 2056315) (lf 1117009268907638868))) (node (node (node (lf 13490004101) (lf 9371720700947792756776) (lf 13490004101) (lf 13490004101)) (node (lf 4362575925) (lf 7231862342004387381256) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3391797)) (node (node (lf 954862087049461892) (lf 7600923348458071916596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1646665) (lf 1071944681774759950) (lf 1646665) (lf 1646665)) (lf 8389501035) (lf 3342709)) (node (node (lf 8412526040113556504708) (lf 8855392031758801862734) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132505178595529) (lf 1310780) (lf 132505178595529) (lf 132505178595529)) (lf 68727329300533) (lf 864790088797028387)) (node (node (lf 1417385) (lf 10738098236) (lf 1417385) (lf 1417385)) (node (lf 680011) (lf 12752191550) (lf 680011) (lf 680011)) (lf 68727732019261) (lf 1144046259834699888))) (node (node (node (lf 368653) (lf 8855446054063609479208) (lf 368653) (lf 368653)) (node (lf 8523341855) (lf 7010429357724455305228) (lf 8523341855) (lf 8523341855)) (lf 6912794663) (lf 3342661)) (node (node (lf 1302683) (lf 9150593965840568942644) (lf 1302683) (lf 1302683)) (node (lf 8560262138234951729288) (lf 1071944682177413140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135039063399366828) (lf 3539325)) (node (node (lf 15637749927) (lf 9298276022413756923988) (lf 15637749927) (lf 15637749927)) (node (lf 64327135043605) (lf 1099008062188847212) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493) (lf 1008911880586788928)) (node (node (lf 33538661834773) (lf 1062965521542905892) (lf 33538661834773) (lf 33538661834773)) (node (lf 2056395) (lf 8781532989073698357310) (lf 2056395) (lf 2056395)) (lf 14093884494345342271550) (lf 8264916051025648255006))))))
set_option maxRecDepth 524288 in
private def p24869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106c302860907e217442e78481071611ac22b4d078b360f0c0678d071a3b18bc37c862301d934562b0885c9a0f106c68a885d0b8e341a689c3bb07aa0f641ed8d129a3703b468cc10f1a2f32ac3114cbf81ea32fa61dcc3b01d9345620d8263019e043c07a87e70ba6341a689c85710aa214c2078373019e0d541598383189e01aa688c0e505ae0ee2685c4090bdd341e1448604996312b465846158902119c30a43879a0e0e1c42f841b1a16215c1ec8d0d10aa101c216836f03e134360678d0c9a1f0dbc2164d0d8aa23312685c3c9081e109436086c30cea0e1c42f8d0710a2174c20d859b1a061812684c5690af2115a681c26d052d15c62cd841b0aca15c42e38d029a0f0e1c65d885e9a0b32ec4284d038c063406287851308ad33fe2078cc9185533de2098cf699fb1c0c35c4cf7884a332635c87030c6e046a661c6c30d460e12319c0fd0112048a1c3c63310aa33243f3838710a233dc427857510ba098c6614cc587860dcc6624cf7870e214412f8cf68ccf19e43334cf799921f9c1c388510c66330c42a4cd58526333636086c30ce9332e1ed84b50b75331e663869c870f33243f3863310aa0dcc209855101ea33346658857082e32dc0678cd510ba1704133884f047a0a8c136811b0c6e18e438186f90c5a1a6c359810d070e0c5c1f54ccb99921f9c31988551996034c427857519ee217267dc6b919f31c0c3804ccb8c66332c42a4ccd99921f9c319885519f2333442e4cf98266215c67bc5c118561ae467ac7030e0233c2666c63310aa3334669c13310ad33362ba884f01a6332e1b9855119993326319885506e615446648cd310a204c442b83bd019e332a669ccc90c6621541b985510786033c1c286a30d861bf467a885d0aea334c4274cf584c6325a679c5c1199f104c2cb82730bf5332620e863310aa1544664885d0aea32dc427885701a6333a676c0ff083a30c412b80e303f133262a88cc904fa2d92664c28310a2098c66446338ae6217431988570b8215ec42784130aa2099c6764cf18826165c13f85fa99df0a0408d46338ae621742bd884f0aa2099c3198cc910a1330613c8cc08c67099c20b85c119d204c43f380f5019a18ca66bc0f5019a1704319c10f19ae18ca676c5e50dee1be435d8ceb87921092674c3d5080e10c2673c5fb19cb1c04381866d0525338e28285fc9993165c1398cc899c3105c65b4cdf85a60c0266ec6f90ded336e35d8c2a99b31a8c66bc6c30dfa179266ac0cf06e603d465a83c307090bce17986838d3a1be4341469f8dd21a7a661c2791985334e0698ccf19a304bc42b4ccf86e633361de8ccb870a313c6154cc98826170464b85fb0dee331e37c8704998b0e14076869d0df2188a661c4130aa203d4660885d0aea213c0698cbf821e32fc3174cc18826325c37b8cbf8df218e408d4c95819e325265ec6370e061ae42124cbb8ba6166c65cc41b050a181265bc3d9195132d634f86e90c62043a659c4810c05311e62386f69963166c20d84a708ae17442878602995f15942b88456995b1b0c31f4cab8df218ba654c4090861329e36086c30dd932961388ca3986a32861498c9f8c6e3276381866c9937106c64cc59b0c09325e2e085e4992b03d461a810f0c6e1c0c31644ff882e13fa649c40b07aa0e3a0a6c025029932461e780f0991f0c3c61f448d80d23192245c48d09160ee2646c4d70a3d31ee3768c6b8d8618a23f5c46709f11b4e24484d718d605aa334c48702fe31ea323c3a3074a1faa135c64704d61b4c3344c8b880e0e3a644c06f0331019e0338080990f0b5418044e98a5613a2642c2d7003913a626484e88dbf0f4c1dc46158a7213021c4c035071116f630a86de8b6b16d41d285bc9907132c27b4c818206040400e403980720072306c60d000131fe08082568c1f183c000465587a60e3a315c6f10ca9186630c862a8bdb17b41f885f4858f0aac1634c7d890212fa63dc04702d131e609f803708f2057263bc4f518eb1334267840498db05ec09f8c7502b610fc2208c6c98eb000c00281690892066232cc4d103311846308865898e70aac01b847905850b16155803708f20b12638c3d5072131be26884f898db05a4635c00d033131a609f803708f2056a322c6e10c89319e0378c6589ae066227fc40707a210ba27dc4fb088213fa631c7030c6d318623885ea98bf0e7431d86e90d5131762a6821b0b15316e42d84a11161316603a840498af0a5c414c6e70dd219c23f5c4170856180c1ff833c898f131c3f58829093e209a3f9c6db0d0d1fc620b83d706d610ba263c4c70fe612743f844c78942128c42144c5898e10fc2624c55882e0f642184c5388323102628c4d70a41136626c81988baf096c2eb85d508ad0c0e07e801c85fb0c0c1d182fc87130aac1c48475058d134e26a84d30809313e35d8c4d8df21a72625c383021a312634f86e90c61311e37c86ba988b097c1474697860e0c9230bc6170d2d310e1eb841706ba30fc1f7842c98830b4c1a14c3f85a6105c1ae833e987b174c30345258b9a17ca291c5250892148a61dc6370e06188261cc5fb04ab18fc361870a84a709542018252986f11a425e4c35882a03d46164c3389da13cc22b4c3181fe0492617c3cf0b5130b6138811a9857103c1de842480d70f24210406780ce01ac2024c29818207e2613c1370299) (q (ReplayFast.packedGroup 6 0x198433187030dd2188435c865101e201ac0eb81d900aa0d1c0418501065e22d462988be9a0722a42078ceb199a340a119cd990465366e13b82969a2b15cc68a4d99870e324e1398c929b230f0c6b34c938b2e3642119c233114a0e1c450859704fa05841e482390cc21c0c31080ed018e0334067888d113e15d46494233846622a4468840f10b2365e36086c30cea364e137829684670e1c1198d931b2e09dc2098d550ffd365e2e680ff04ae07cc13b8593046a19846cac7031881364e13683870b26364662087030cc2363e0b082389b1b0d7c6294c418cda0a5a3a3c7090ca71b6c3294233914208cc3fb4701846e05cc078423381fe0f1c20985cd084a1ae438186610e02095c0f9859302c209f411947018d821b0c37686b90e061c0433080ff083a1d1c2c9841304da17fc280850d0a0a058444e88a30b5a08cc25181f31136096c1af8c4105a601bc19e830d0331362e0c8825a9b13033c0874d8799ba19ba68ec0cd1a3a353a61cc413187135de1e78d769b0b0f3c1b980cf0ab20e146c1ccf10b51339e2098ce69b0315442f74d6f86e6033c6b74d7f881617ca6bec5510bd935ee2b5845699f7103c2e08cfa9af318dc380811b07d217ea6bbc0ed18f616a26b2c5c10b260dcc1e085591ac935d60678cc4987330e408d4d578836355a6b9c3f107e6095a6b8c3731adf15641c24d6d86ea16041c74c9f8236327c14b4d6b893a13845bb4d69882e319a6b2c3850d3a1a8c37c86c30dca1c1437e85a70bf214ac2f14cf1989a1b9242ec37305660e0242dc7030cc1215e67c86e28d4f1c0c353839c90ab167c2d0845690a30fa4678484f8bde15442d447e7882e0da439bc3d7085919de33c86768d2b1c2431fc6db0d290e1e1c3885b0e6e214409687e71aca215c31f884f10ba0f4442a8c8b819e217e2ac8cc4909f0e1c42d8d6510ae03d420a85950c7e217464586e90c76356a31fc38710b60f3c2ca84090c7e217c2e3884f01da18a436186ed185e154469a463f870e216c1e780f5082a09fc08d86370c7e1c0c36186210e1603b467885bf109d355e2e38604909f0334067884f10aa33462c08853881617ba428c38710b621442ca88530fce30d413886370c761c0c37486e30c42198c11a81f3194a097c427838710b6165412483cf01da30bc06385510455214e39b885319a1322e1c3885b079e1b9c31285a901da15442ac8c8b06ea215269cc26f0525214e428826f070e216c4288d5710be0a241248bde8e6f0e1c42d87370fce214c6b4885707a221540678cc50aa2156469c4d698776357e07a84151abd359e06780ec90a7359442b84171952214a697c41504fe34ba6b2c0f5082a0e1c42d8d61878e357e21286b90e0618dc6adc27b023521661e3842490a7217420b838710b610d41b7836b09f621642628853183f138424e8c1e8e6f1cdc1d38d251ab533ee2fd8cfb0849319e1b784328e6f356c6af885f050e107439b85d301fe351c0938d2318ce09626afc41d1ab6357c42b8ca910ba17046b08d638e061c046014d618c421b8c1c3885b0b2a34941d683cf185e03b42a88c8a9abf104c1c3885b078e109435c87030cc21c0413e8413070e216c2ca85fb0b7e03fc1418d5d84ae07cc11a4d5b870e35661248b509aaf09cc2098d55878e10946a9c6c10d8619d414b4d51883a0a246184d2d8796338e24e85ac99a7104c1408ce288430f141ad84208e730d9c1a14387870e34b439c8cd29917031c0678c8b10a9353e0668267021d1ce639c885f082635443f38ceb01ea1ce442f84131a9d35461c3812d1a59353e35c87030c6e33ba601c4130b2e300a6a6c3a71a49352e27585cb0bd5352623681589a4b10746924d2f8b8234bc08d4d4787620edc692c2831861324e1ba8c929a2b102c1c74ccf8e061c046674cc986ea322a65bccc919d5190633c8640870f0e1c5a84c0384fa17ea1c3cd2d1a4a1ce442f8597047a213c2098387196e0a746a2885702621f9c13f80f518062f9c08d82010c7608d4674c6e90cc532de6968d25047a213c39c885f08260e1c5c289f11a8a215c6748cb71a2a21526a2c3c919d6350e0768d418d7a34fe37486249a7b13846114d3b8b3a166422b4d2f84aa33c2696cd2f1a5a214469d81349a5f34bc42b88511a771ce442f83871a7633942df85c11a16217269dc2631a73217469bc4091a6b17342f74d33873a188438186a69a63097c13b8d209a5f214439c885f0826165c1398d2119d6098c35c86c110ba1c0c36180ff0b9a198433a82351a0607cc12b4d2d90a21ce442f8d2d0fce09e407a8413023618dc381866d0526098c42e86b913e232dc675885699cb09cc6728cce993b32743804d2188263482696c41d10a21ce442f8d2d10ae32dc42e826316bd34b620983c9084a1b0436186751a0609cc5b24d2b8a2e0cf2201c41b050e0494201860499fb33f431b4d298ba2173c22b4d27805a036400980809a0b0de42e7854e8e731ce46824d25847a03344274c7186ea31c2691c41b0ba60a243054d1f81220cfa689c375071d341e27085e899470dd41c54c958d861b0239cc7390e6e0e1c2cd8d130b66341c3f38d23192a215468f826d1945328620a8ca11859348e20d826310ba174c2f686030fd7132c29c87ea9a0f0e1c2cd8d130b661cdc39c8d0710aa0a2468f4d21879233542124d1f86ea) (ReplayFast.packedGroup 6 0x178c2f483e502160ca2366c4070fe11a1e1e785591ade33c42d7438b914a0e1c17888a3093e0644453810511360154077889f080e0bbe1ba8055079e31ec1cd80f10c4e18a436d86c30d0e1bb417785af056215441c540ef879e033c6b7869d0df2188c07742f1820a22940c888a705e21f9c2038c8b113d0bc64528595020a0bc41c3841b0322229c44d84a30d9a227c2038d0e8d9b0f3c2ac8d6f0d8333c42d54105914a0f3c1c388a1081e33ac36086c30dda0414451849b893e36ba24bc4e117f104164508b4d026a0e1c4528191114e103c67586c10d861bb435e86e90c4a375444d836d0d761be434e8d6f113e0dd434586b90e061ac41e787450e92376424b849b1bb616a42a8855b0aa637741c7839107de0ac46348651113a103c183834b064a0c8c03e85db09be10f4366866b0c96053c4fc8b07020a0faa6eec40f018e3512044c089011a00726edc59511492d360c888a7114a103c67586bb0df21a746b7889f070e1b0436186ed0d7a1ba43128dd511360bc46a280c706da0dd41c388a51baa226c1e785950b5215441c7841b07de131c44e834b04922d326ecc40f19d61b0436186ed1baf0f3c6d74d6f879e35ba6eac3cf00aa03c268cc40f084933ee07a8d2a8dc316542d442f1914a064445383871152104c2c983cf1b0a227c17883d107a6228444d86e119d50bc645288a919f6375417846eb9a3203a2178c8a51152164c0c888a7070e361444f8cfb080e0f3c451849f0b5a1bac36d868705e137560c888a70b2637442e0812f0fee03d46e9c281187131ee1e78055094603c463d85ac99f70e1c4528191114e22a42098593114233ac1e786c10d861bb42d6849f1146128c44d849119f609b46ac813506da02bc050841d01fe0c041da812a862b03d469741078b2617042098373078215642d486e30dca1c0c37c86b10d3a1bdc1c283810bca178c083831507d5374620b836f0869373e13e8cfa9b9b105408d4d49827e35226e5c0c71a2536fe2e585c908ad1a1637486849b6736cc2da4dbb88ae32bc2cc85b29a3f13bc68f4d67879a03c233cc6250dd219c414946358cf218d244cc4091131347e27584569a3710243f34cf7882e32a2370c4a3193d195e3708656993f329c2d64c6799ee0e5c61c4899882e04bc6334651883a0b4c1b08d1e84670dcc1c141918b9a064407a8651082e10241198dbf07b236a4216836b193e359c1368c9b113222d412f80cd079a346a6b3c0f5082a046c31b87030cda1884147825f0bde223c6dd83cd1acd327e07a8279193d37261c582b709f1371e6cc82989b7f07c43288409082e17346e083a507a236fc2f785f10aa2371c29e86029b8f35d44644dc5819a15746624dbf8ca206442048dc107a208cc2e68d791b0236fa6e1c25f1b61370620b8d0e9b7f35d44624db1882a033465f4da5995619ba331c63b0dd2198c6c74c0989962152427c49f094622ba39bc2b3181108ce3288409082e06442e68387109e22941ec842d06d60dbc44d88a3079a128417887370465213e07a8415079e08cc31086270c521c0c36d86c30c6e1a1c376811b04da0f3c6d28409082e0bc41d28605109e22a2178c417085a0d1c1b583651136227402a82cb05e130b629b86e70dd21b5a328c1910b9a19446d88c2d186a18dc38186211b7e0f0c46088538ae6214a6dfcd6701da23040638d1587aa3452616c3c9185936f61388cb69b7715d42b98890985b06446168db09b7304fc1144c2d81ea30b265ec59b0b6d30b620a8cbd185936c6328819101ea10542e688a119d61ae43818637082a33bc08d88a904da326a6cac2291b6208aa100c2070402043a6bcc2790b2610546ca8d788ca30644328861384ea36e2000c0010d6e184a6dcc0f5193f105464f4db784f232de07a8415196d31960a18c649b6b09d43304db38a7217b2677c41519dd36c6019815a9b5f16542d64d6181ea10546b04da78d72356e38186371a5710546ad44c785a634aa0c8c3870322105c2048da7098e0f646d4842d0fea0d1c1b7836506d620043fd87f9019a0b2c02a83cd094203a4661c2f10e6f1fcc31344c78322369c4018409079e0e1c2e684c71b5e200424f8737049617bc2a885810b5e1ff43768373019e330a351c6c30d451cde20b8be3016a1cdc2624daf879e102420b85cd0fce0dbc3fc842d00aa0f443fe8373019e03a431186f90d3a36041c244c7882e10cc3f8836f098e36b62628b7a9b571884347c7030d1d36a62e685750bdd369e0978409082e319c0f84da18826164c6d04659828619626d2c409093e128c45187e71135368e13e8d8e909f164c204884e9b43141429a85ff1b3f33e436a4d9d87d2043a6ccc0ed1a7e19c268ac3751a2935561b983c101a615741c24ccd8cee0a62622cccd18891b6636d86d89a07167425385b2975f0ee42d984b505b9195620780cd1a8906460c886550ffe04d42e68baf193635625d7c7f70e2a1c4420d85cd04da1984401859b0c0607c42b8853d0bd919862078d548cab19542e68289193603fc12b814504b209241c3841b04de05845d786d3187919562e682891936194645088a5081e0e1c1e382330c4a1ba435e8cea846703b407880c7019a033c02a888d113e226c0ebc3750816160432a41918466201c454838711a203fc2e68d0304ae09640f981910792103c13781610462))) (q (ReplayFast.packedGroup 6 0xdc23c815e9bb3329c2114dc987360bb22d7c49d0b5d368e63186b90845353e34286af093a0bb41cd85ac9a230f3c2114d0f8b8e180a351c6a30c0533ae1838330998332ac6a74c4b876616e2077c0b501dd2f861e48d431bc10e0e6518d1301ae0b0a077c0ef11420f245f040ef81de0e0a5f0c3831bc2350c02d80c7019a3454446823f03da229c45184fb09c22f8253ac50504fa17fa1c1c89f0786033c6608a751896108c450836b070529d6660889f019e0f0c02d8a7500c20e0e44d82b30705330644f80cf0786013c53a8c4b084622841b5889b197f0acc11986a50c323642625c89f162f1af469f8d9094eb033c1e1805b14ea08cc34d8c4d18c61aec21188a1025e33ec3fb4a7585620acc379889a90b3140c19846f389760bf2307c46b057d046e02b860f0c3903be1ea86f280b70e1c02d889b00aa046c1a3885901dd2966203843081df03bc0c885e98bd2229a08dc0ef00b6226c08d84ff11420d54077811b09fe22841c3805b11361c0e02a806a81df016c44d838700aa03bc1a3870310b30dbc3a5c06b11411c0e07780b100b6226c1c380550322343a077c05b1136046c07783d50e061bcc1aa88a08e07016c44d8387015e1c0a39cc47105851c0e02a8a74804f009c015838c871315ec651405b8322229c1c4805b06da17a664c88a280b70e2408d80ef07aa0e1c27f88a10bd212d4381805b16f62dd41a5889d05a60be46348b2f02e22ce404e81690a2a314a381c4ff11420e1c659889d069629646ec8b6c8bd3046c2f488a28dd30d6445145e989fe22841ac8b7487130644453811b01de0f541c4834706da0d841b588a3113a228418384e11bc21aec655868b19ba0c8c19382b10dd2179c2f48d9d0aa21be606383908713046c07783d503221bcc09a841d0df202bc25a83d50de622841ba88a70e960c0417e8cb3076a0ecc16a82d7113a2ebc1a583890af622340668267162d1be608d80ef07aa1bcc4508191114e228c1ac84fb19d51bce203842c8de3165c2fc46e9821618ba373c34d09c21b6e19183310d1e1a22369c3751b911b2e20a8cbe8d930dcc62546c78b2e368a107c26319810836106820e898f0d7c26346c388321ce20a6c46502991ade20788588d6b107468844e988b213a20fac1430da5064e09e81f4827704ec0c942b5854a0ad20a7c137029d0cce2088332870b0dcc1c2438186e60e022fdc4130bf5047e20a811e8233105408c411d882a04722fec4130bf917e620985f88c03104c300433988220ce219bc411066d0cc62088330866b104419a414b826e052a340c6c30d01183e379860e8cfb1bcc33e468d8db61a32354c6e90d511936374864c8d5f1ba437346ab8df21aaa345c6f90d15197e37c865e8cff1c0c357466b8cd619fa168c6b705a1187e35b861e8d671bc4359460d8de2183221ec6c908791ace363843c8d631b2c21e43eb8d6a0faa357c6b107d51aae35983ea873b1aac1ce46ad8d5e0e72354c6a907391a06356839c85a31a041684421881e10826f0c3c90847103c2114217842e153406181f88bff104c2ff4ddf8b2a30ba37bc41b0ded32a60998d689913106c6544c5d82863222246c143091930f623b8c5c89b3050c26c454f883630f20afc13f02bd057609f815c857f0aac15f416b86f2153a062c37b0189056609f815882b704fc0ad4157827e055a0a0c14102d510ce20b84328863105c218442f882e10ba216c417085905a60a0816882cf05040b34165828205921c9c37507250e361ba838c87230dd41c84311855e0c42160c2ab05810b0e15582c2867f106419f4435882e10d216ec2ad05b906660a18198868310641a0433d88320cf21a1c41906850d1620c83448c17106c30546038836180a303c41b0c0d07e60a281f8985305146144129883a04a2091c41d024530c620e8c30824b10740924127883a049a302c41b0c09182620d86089bb7171c64d4d058b3e3412334c1410cd131b60d88c6c9bb312440ba82fd18d22c9a095c41d0255351627d84e1169d350616a83b89a1f228c45384fb09c229da675c4e118312d36659889d05fe0ac45a64cb385a60d841804c9989f62ec62708b80969b1384183832280d70f2420780f11a8201aa583c3db13f312d42d946fd90ae16a237bc5a119651a8e2be856b1a011a760b08bb085df128c177463789d621522fac4ef0afe17d2319c41905a60ee2107c20f172d18a620e86328237227c06783c301de18a434e841707b61a8c097836b0fee10b41f880f501da18843818637082a33bc08d88a904da3262351c0ef0c521a7420b83db06d610d234ec89f11421a1e067862f881e3512314c89f11360e1c312c0cf056601541df838386e60e0c34e86f90c4603a2212c6a30df90e3e1df840f084a1aec37c869d10b90e2e0b08bb6820b1a0c17640ef8322229c1c388a5020a03bc44f83d107a6228444d8329881e33ac35e86e90c4a3752077cd6f0d3a1be435d80ef11360f5c45082f1881e33aa077c05501dd041645283870322229c08282f11146127c1c58687113e1b34194812f0fed0ca6343889f080e0dd41e7841501ea0ca42a8838f018e03b431086230c521c0c37c86c30c6e1ac431786ed0232043c2d680830bba0e641f58305060e30fc44e43298d0e227c1ba83cf0b5e1b9437686f90d861a2c37b862901da031c1c682b109c2) (q (ReplayFast.packedGroup 6 0x373c4644e959d16014434386b3825a1ffa33dc6b30cf53a2e7458e931d1f03d474788c09d27033c34388cf10be2332745c0511d16230465b8cbb05022322745c05119763a2c067862f11a13a4607a8e8f9a563a3663186b905e13a2e07a8d2f04fe32dc4674e8987de10b2743ce810bd936ce2e385710b36376c301829d1b653a1603481989d07372c35c4e818a8616d273fc02b058d39f615784049cf7156c2d44e798a2e0cf273bc2550bfd39d625885b49b9f165c6e74c038b82300a739c3b7025539c626d8075033139be61586bd0d5e3792677cc6319dd19963328ce9195a39b638388509cd709f411a4e69919221443fe4e6788de162a732cca71bbd398e2e982569cc3056c00181688cd70f0c1e488c08c9719ac3254e5f8a36146422b4e5d8c061814280826d1ca3394419b4e5b81ea33ba72cc0f51b99395e0698b189cab0e04214832a9ca71b041c04e518d32190408f46818d021bb2727c4091b51393623a82be9c970ecc1804e4985a60cf2723c6bb15e332ac66e8af09c8b32546f0463789de18da721c3070cfd390601882c09c7f0b2c67540ef877a0d5415980ee8c4f189c1c24e3d894636ba71dc59b0b7538e62e38e378b36180a71ac2b3046538ce2cb8b4c9c6312c422b447988f20b1a717c63f0d7d38b61a58cea9c5712446594e29899613e252cc3d114b1389e1eb836908693896655810c9c4718fc38485fe85e70acc17982329c43360c1c24e1f80620b0a70ec3310d2a17e237fc6190dfd386e1db81249c330d7c44d4e17896e08fc2da4e158b8e17ba702c5c10b263812709c2891c1938462bd823f0b6d383e35487069c1b174c3024e0b8c7e18f2704c5cd0809381e2e085f89c0b140c2fc4e03881210b2700c68f19f20cc46f6c3e50bf1372e6318cf910a321446774d6d8aba03446bb4511861a144419e4d5b8b82353e2c985f895fb004c06c46838d060e02453c06f18c9228e2c985fa913f14342ff489d8aa2372a19dc4d306760c4244dc2d3067d1ba66818dbf0bdd12ce165833280b700ac160405180a20d1c3748d4f0b1e016c0f684b280cb019404044b3914e1ba402883471a9e13fc44f805b114613ec1ab834d09c2226c44e83d700c20b4c65982fb09660b1c067803515f9353e3748051068e37b26a2cd5b01d9350e3858d11995a0472661c3d9085932fe1d1842c8dd3016c0f686e897630a0465b48a981ea0462452c0ff025522862e085e28dd322843748050911b346407a86b918c60462346c06107b612ec6594627989a1aec68c45e98d2a0cc224ac2b304660c8c214c68d0d4103be1198c4d0d76108a028c0ef00a210a41b5889b06de228c1b2889d079a1254452849d111a189c2f480ec820b0acc08282328c4f0b2c18386210c4e1a3c3f9833105da140c15988a9113e0f44644488d8852014424a836f11460dac44d88a5093a0d9444e82cb060e229c27085070e930cc429786dd8c2e1b722f4c36f0bd2031c20480cf019a227c6b6888c892b10a4028836f01de338427d88a319c22ec4453405180a222843a48d110792350a028c74900a2013c45083c91a221af469f80f080a3031c06580c9019e227c45084290e92344435e8d3f0d5e1aec34586b90792103c0788051092a229a625c0e300392f862c98b4d8b8217ea3a4c8a10e922f8258dc0ff02452bc66ce85e48fef318c67d474b87b612ec62582fe8e93229406380ef00b6033c066889f111a345411f81ed1146351445347458b020e4a368c47505851a161598b1a8b1f102421945898b1e110c2c444e987b210d2214c0ef16e9031607180c481df10a46a780ef114a0f3c3a5836b06de0d9444d88a3113a12741658cc301e113261c9842b98e608ba214cd4f014603bc45283cf099210a4097836b06de0d9421587f71136228c44e80f5060e0b2c27485af113e1a14076862118c61a3c6e6833104da140428188a90d2f171c3034685818e03346898581111916be0678cbe89d3228c45384fb09c2021c57844c99a9e03bc45288a1099201462ec8de10d7a34fc34286bb0d161ae434783cf0e921d146c880ed113e031c06680cb019216bc205888d114616041b683670726226c44e82b100a20b2c34b830700f60bb4191833100021b4427444c981de22944538c8b113e22846f086bd1a7e1abc35d868b0d72103c6a780b1079e03b406380cb0192125634783cf0e921d142ca8ddf0b5a15442ab855309222d3444d8051093a0b8c174849511461a9c1b383df113a0c94191833100f613246ffc0010d612d361e9836d0722228c17a8b4c9adb0f446b64d4f9a9e37b60978ded0fed37f66e68cad0e1637ee28285fe9bdb37dc6f64df985a21ac26fbcd5b1b2137d61eb842c9ab703d46ad86209a9f016c0f68d4e9be30b8c3534d4f9be2227c4508d4f01de22944518de10d7a34fc1e785af01d937ce29583308b5f102c1e780c7019a16bc446889b0b020f4c6894df1914237be58b8de09a9f229c07788a51916227c6f58d4f0e9537b66f5889e9b9337242d34d4f914e03bc4528c8b113e353c6f5c40707a210b26f4c4e10a5d353e02d80ef114e013c4528c8b113e22846f086b90d761a2c35e86af03da353a6f3c3070665353e45388a51142103c1e788a3147616542d686a709221274164889b07a62d322d7c6af1a9e16bc1588551072537962ac8dde9bc7) (ReplayFast.packedGroup 6 0x3b8c0b78451088a171c303853d09f206d47694c099dc605bc005801b002e00446ab83a50b8e30246688ef49813171c2f78c5b0aa23b8c0b78c09171d316e2e3853d0c0d3026771816f08a2111429481e309f12e8e6ba87b8971f35d43dd4b378db21afa556c40b058d2a9e00480150101296e1d983a514b511d623884750bd9296e17f80b105f105be0f18f15154e2ab46ab84410b3e05bc6048d7303f2004c234c1991da505be2e386071aae16842208b8f074a318478c852103d20e1c23483b31bb615fc2f785ed07de11cc2388eff109e3b4c62e833f0166296c59b816f1651213e1c3884f18b6234a5c7c5c71aae11042cf86070a7a07945c74aad954e11046ab85a10766171c3038ba30c6e11bc2f783ef155a3b3277fc3b3074a3bfa766cba308de11042398ecd173d3bfe1b082f8973f2e7c5c88aaf03522f1a5cfcb9f034606745514b9f9e022e9254eca9d173e067c55c4a9d8346067454e4b8d97822aa40d48b8c9d9b171c2f783ef0336355c2d083b30c0e31740cc852100d20cfc05a8b5f17872a540d48b2e9747066c2208d570b3e171c5c7c5f10bda15fc7664aad9e1a1482553cd570b8e181c78b885495332ab45c78aa703422a625c7c1a71dfd2ab655e8ba3033e2f0a550caa1034606a45c74aa1955a06745504f19851a078c3354bf1834e2fc278bc4cb09ae3b4c2f84f159aae16840f481669e273b4c2f74f1188e617b2787c3591bdd3c3604c80ad067d3c2e002801301b53c2600b800b01013c1e6b985f09e0b1f3424e879e9e0711cc0ad4f019582067c5e34a8388ee0562540ca83033a2a0277fc1ad171537ce01781569813355c1d285c70c0e376c6f985f118c2302277ec1e9048d3186205857d18c2328a77dca951702069c5a44dd99bb216b25d9c1611765327e1e3849f193e3462598c16116613be60c281569def11cc0ac4ef581b20074155838c9de7102c277857d0bd53bc61ac84229ddf00cc1c94eed88821482775c1410b4212243054ee9810e0472773c3c719c73a0c68c41298be204a42f7489d8d5e34fc44e413d878e0d6c6ec8ce2827304e409e82369d3b3a7435d4ee584a6095c08181989dc705140a182529c4b389431c4ee1879e03b244ec3cf113a377a76fc3e50661227644e80ec9db7328c76d8d129dbb344c65180c11db700d406c4ed387e20fcc12c4e7784fe39dc72d48578b8216a442b85f89c430ed4072833f0d630c3c00e46a387a60c02300c449097917a613e830287bf00b4018838c8607143416583070bd21802044ced3011104a62e386370d450226044805d9da604a409380e50605016602e805900390c260178e2085a30f7c18383090d4e1ac401f82d08cf70c9c19583090cf60ad265cc5d319713b6607a827f19fd3b5e07f81269dab1544653cddf194e0bc2047c2db011e0cfa25cc06109713b4e07d80e30249031607d80c49da30a0c0934ecf81c63492766c3f31ae609640fc801303313b2e25280570c3e1b3a764c0cd16313b1e18383349d8b15446bb4ec389e217c2760c0f5079e033413d8c3a9ccf140c2ff4df39aae171c2cf85ef1cce17c2625c0e5189521661ab83070596216224ac357060e37cc24a4ebf819e0f0c75ec0f518753aee1b284329ca30b2c13d8e509c37141c4b244039c3610c41d283a708051a0634085ac9d730f5c1b583009c370fcc1f882871c360a1c3024d838ab2360a360c3c10d820e1275bc0cf16053ad61eb836b08693ace35785ac9d630acc5b54d839b060e02752c0d11d4939460438e509cab0acc72a4cd999b20e122e8c5d10c153abe27385e6897312e41b682fc9d5b00cc23b815e9b4312746d04eab9d5603b261dcc3b1b993aa62ff88570b591216242848307713a76345832688d311a474e4e2188e607040af4c978b263882212c425192d1bf62e086fd0bf53a6e6ec85a899b70f3c66d4e9584ae13641294e8f800a066273fc363086506ee0dd8658832f065c22b46678cce1c32710c3c10ab23882732c2e916d5336e2ad8e651a3119ae028866b0266336a6d9ce7f05f1336e7478e9a998b1814303859f0c6e3404627c57f0bd92c5606680ec8cd70144099866a8d67313c6aa466b8d6619aa428ccab19b503860678b1481bb038400380dc8d6701443438d910c42318c72d86b28cd73a54335885100a23aa46d980cf0d0e1d5c3aa88cd11a216546c885c7198a18842a8885b0bda13bc31b8d570c0609b4680823503e63412755cd3f0d7a30aa6d9c05110a219ac74a8ea90d0e1d5c3aa8db311a13aa606788cb1b22188c69f8cab189a1af41198423063a043409680f510013a9e1ed84b505f13a962b08cc49d47164c750c2811bf92146028813310a132b672d8cad0e1609fc2cb8dfa9d170efc24a4cef8b9a10241e180cf0b2a36047104c6f821a33bc316485180a23a2c428866b118231bc4628d190d7a1abc6d7849f1cd307a41c34c6f918219ac2948d190d72318c67c8cbb1cd231bc32a889098df15d411e8c6f0b69214674588511d3f04b402848518a52014434387ff019e364466286210aa2318c67c885111a2171c69a828507de0fcc6ab854f016a028412c83b30b420cfc6284c6f98de3a7623385ec9d33033c1c24c6f8b9a03fc141825918de17b2749c1d50a613a2e0288e8b1d323a4c74dc12d0ff93a660288e951182231c3358cbb1d2f)))) (q (q (ReplayFast.packedGroup 6 0x11dc0ae443d846a08e40c9847f087939b631d8e6c9e3b16543578ce91bbe08d42a881f304550a7614e8b5e9e2b171c2f84f0588320b4c19d4ef9850a153a772c28505453ab65f98bcf034a3062450c55909ce2282753c3a51c193a0e169830e8ba33c3c2e884f498b3106c2e98c5904b1132668983d309911b4e1e986d29cc30a044c44e318a0e384436e8532940f164c2828277140d38462838ec69b0f361c14a4cdf87ae0d7466f43339c160cca616cc2d0b59360e6318cf91b05365611a80c70aa207cc1164cf581da30ec31083e919e9360e13c8d65914634a61f48dcc9a0b0f3c2d64cd9855a0ddc1dc468389ca14ca163c30105f611ac163461186e61aaa176c68305d910f6308843c8e631cc4399801c91370d8444d4c9f89c212741ab830705961d22633c2b31b052e362098cf90d4e0f844514a9d86ca10bc1d183a7067e10040914a758b2a327a42bc59310ad0bce1df82f2820b0efc08245ab879e16aa4ddc4d1137529262cb8a74948b0d6478a4a4187aa3842107c0f5041d11a60348468946700a477c44c787b232f20a6c41b098d04de09b814c9463104c6b249a587a22692201c131080528861128eac942f10246614a138b9a334236fc1f71a091ac61a1834105b61ac22cfc5a10b3e34a4680860686770dd436f4071880a01c419d46db860e1b6a373c3070dcd16ae2ca85aa94230c1c1a74a0585560ab4226844507a62812507c5750bd928362b08cd88eb31384273875894170f442038ca294070abc22882ad089a0d945014a0985560ab4226844507ae0dac502c2f905f6018425f4a038a3e0cf24fbc51f068927ce0c2815a93e3141c28687de93c33c143e449dd953a2e320a3c147153206ac550424f849e10124ecc5cd0be1272e1a583550f3527261b389c7855e0ab473c49c585560ab475349c3830e36524e0c1871e8126ee0da84f8935f0acc3bd49ad8f4e0acc3e2430f81160c3c19f44cd9e1e13d42668602892b0b2c1e682b3019e08cc082869b0d1e12524d2c407071912ae2558e30933703d463349999d063782321c6410e1a227a244c87304fe1fa2243c03107ef11c416341d584fe24ba0b8c86f10d21564438414b87ee0fd40a58f2302e207542438f27053e27720eac17103aa121e4e380a113c1075614d8f2682e305c40a589cb090e07540e68a1113b23c9a243c17102963c944f941d5942628a40e381a3033a069450589bb140629040bd8f0282e3052c7a289cb00a2075414d81711492073450b426b890e05ec2368e6082e3106420d852303d614fc1c3817104d6071c507417182e23c744cc426b941a106420d848904d507560a581d5142109ae0b4852700063d0a0eac9cb1e8a014420c841b039a071c5188a090a4607ac799414b9e8a272c0fd83f5134a3cac0ea8f1b09a23c94772819903ee0034002801700d2190c4cd89f71442271c51889af0352074c504814102ca10fc0b681eb09ee052c2ec826a934f26ec0d48a029337075451789a513e2272c79284d107ea3b940fb8199000a005c3218069140a2702321c473135a061c0ad41d5945e29143218a3313e2272c0d781ab03a9190e51989f11e56272c20c841d00de31740498099088207a4001815b0c8507560ea89c3133631b424689c503a227220eac1d5039e3d2c24689a69e97280c6368a0a9467269451949f1939609ec20d841d04fa201a4dcc9410a1a24824d6c4d102860ebc1d88c6d08e6123c22b49a5883610744f8829f0515190e32189ad134a06ac4dc4f49828a050c12d41bb80d206ea7a3c16b08ad3d161468f2a943711240cc4a07852e32742ff49f3945e285c0d28a4482e3281c50d817113e53c0e0178f029e8711040ad4f4188da3cfe017815a9e7b152c0c94f3b801a0662502c1a9140918ae315814e9e7311b40c48a278052056a321c643035a06a4513499993e626640ba8a1a9403187c32449f5889213e2321c9f5035e2802315c6430c56064a64ac3070b8232524e5c1e30832106c4e581e70a453cde4a1850d12453cd64ca850d12d5272e5248f27146607544e54f338912059a4ecc29f13b13cc60fb816a9e5f121c0b34047808e05924e5c9cb014227c2022c04502c93cb624381689e5727c420b841d0269338e1e28ce298cf17046334f298516095a78ec045091205a2700c5931c01269e78e89a6894b106420d852288f711ec2524f27883610741454f258832106c29e85229e3b106420d84d71e393c8e13682589e43086c12d4f1f877a108a78ec4890a4d052e011814a9e3713440da8c5c9727008c6134b0b9e362c2c1048b929e3707fc0fe8b049e3314342fe434f85960d3c1994f178a0e0d4c19a4f1586960d544a34f0f899613d2786c3d5081615cc6514f018a2a0b6419e4e55877e395277fc46708de16ca77ac3c5084538061e282cb069e14342118e010d713b360238eea9c470e542118cfd1b9932561a9850318b617e41cb839b084638bc1984c5b8e121c2c31f8c9506620e542114c098a0621642cb8e22896312c42dc473f89a211cc0dc84f888d306dc017808082df171c771816f002e114460485f10e7e0794234473f9aae376c60485ed1dc605bc2e385f10816154420485911d9a316c5c7873f17453b366048ee302de171c2f88451002e07742344c618a7a13e239fcc9f0d0e1cfa62dc7bf0fb63c3c3e64c099812) (q (ReplayFast.packedGroup 6 0xd944924325879e24a430d893c85df03d448c89130b2624647c68dfc84030c9407883d103aa1a6420487f104021604505852508e20e0a100c4150c261a646b483cf09fe0d941e8840905de18741008fb511bd080620a86130d3235a41e784ff06ca0f4420482ef0c3a0b2c100867d0c1a23aa33ec3cf1f6908061e780f5082a24f44728593019a03b46bb86210c4615443538cab1dba08044ed461d90e621b4433860d8b261a4a192c0f109fe0d941a381d50d3210243f88d690c262464489890d010e3d720eac69908121fc46b480f50c26171c6448fa314b210cc1d2826d06ca180c6e685010c7218f4626863f079e075471f891b019e38d20eac91317322432078c613079e0c9430680f103aa24dc493861b8566033c1198f5f0d35075630982f1196e1af469f8d9103a918361e780f50c261a6430689371426238c0668281187518363098cb70caa3e6414088ea864b35641e780f50c2603c41928e91124e033c1598f890d910c961e78613064a3e647dc445f82160caa192c6990c260bc465b86550d7a09b43578f990ec21d941858f6911c90c2e2e38ef30b3d03c66ac86131f6e03c449380cf1f663642078c16d079e03d430982f10d72318c08c81ed05e21af469f86bb0d161a1c31780f112521dd43bc80cb019200ec1ac80570c361874306867d00f60c2c192832708be0ad27dbc3cf0c261a6474889111f6e3ee64718fb5819a3ed27dbc3cf03ae031c7dac0ed1f6703d43118cab1f12043218bc3170c213ec635486bc8d270d5c42c8503060e0b2c3498e1d07c21aa27d7cd1307260f4c639459f8b3e18127d6c1a116793eae23a8e1e9f53339c7d3cfa505253ace01980de986f1bdc7598c370bd53bd61658ef50d7238b63478e2c9ec300cc0ab453585960d4429a4d83879610542c98d8304f230e437186211b9a0f842d68c911ec218ea6acc5a51ab13e963378cab1b3935a62048d689f4732241d28d569f4315446644f9f81ea033461d4d7f8b0235fa264c40b09913e7613a8c3a9f3709847ab4f9994261a627cac3f10c093e4e2918b829f1f0a0408f4d8f8c061b7c68046d784f6363a368c47108de328a331c27b0cc634aa34cc6d70c263a4449a8699125a033c7c7893b01ea0f3c6c886d10c42245c631868f0fe204641f78083187e2e6449146998c261b5c7c7893b1d2224d407a84ff06ca248c5cc80870d32190408c4f8f8dae184c748893506de13fc49680cf1b2203d43118cab021a01fc5b6c1e700a12cc63578dd68daf322c7ca8f8f1662184c7c984e11d6a0f3c2d2890f093a0d5c5b683651236141c36b4f978d1e2e627cacb310c263e4c64589289f2729647c74f9189c62d62340c3cf0b2a1a027c7c6131d222cc449885a509c22e0427d8b5103be0922598c0f50c262cc41b784ff1f1e322c697892e9f1f0dbc27f80f51ba2174c7138b75074a1814301826d0a2e373431c8c4d1ade243c1a4891a9663184c7488c8b124e03d46978937166207b44354b3186ea106c3098e910b2a16940b68c7b049224441e9816d00922cc26e9c5931ba53e3614089189e4b2e047928b7a9f1715441c84f8980fe3e1e0ef80509f0b1274251886c998f2f846638d708da30d5c36847f38ab21fca633c3cb18cd38f61e58e3c9b4b0a546d281109f073dbc5c04f818cba16f42b14f5780fe04422efc161167110e62ef86aa829f064c21c814e8bc70c8c7ab85e29eff191c28b836307de0fc419e83b30c0538fe1a48e3e9d371ae468c4ccd878e3a6a29ac5350dba0cda377cccd0ddd3df618c81109423021c5084f7b8bce0f9419146178c2e19d23f9c3570fe53de67ba88fb1eef097c6524f7584c632926f3c34b1bcd3dce24f849d10c90e0615983808fe70acc24e87f287030f041c04f719ed610127b7c471057d1fce1e587f2858f0b4c1b082c68aff15fc2b684569edb0d8c6f54e538782394a72ec0871cb937261eb835d08591fce1c086a1189a1fcc3728dc898af315c2d44f6b8ba6316412c84db89b60c427b4c49d1bad3d9e21f852099930f446644f6587ae0b4c1ae82fa9ec705441244c85855a32127b0c2e30d511b4624e8e35020a31341cd86e51a590f7e1e883df0da13d7e1408d649ebb140c76386990c7e1904384811907d2353a6d9c35d05a60f5c6d98cde9eb711c423382f89bff12440278cde8daf243c48d849d060e1b5a5b6cb6f1e4a2db226fc4df1bfd39fe272832696cf2d9c3078b6c8c8f145c1b18e7f0c8e10b27accd010c053d5e1588551141528360688a0c9d67119c25e45e58ab21792708c28b04b135966318cf91ac9314e2ca83cf0cda19c442d86af1a7e08d46ef820701d92f6e1b08c5297af12741ab853497330d340438e108e930d34043811f1c16384236bc52f0e921b5c1cd8eb2972f2f6c1048b9896172c2c5cb8bd704062c3a2c3c44508aa161a2d1c44d08aa168c66c4f55888a113425e49f7889a0ab422882af13ed3d4e67c85fe88f300dc23c4737893a1cda7a8c53b0c053d3e23a82be9e9b11bc4dd4f4b8066057a229c44708a613e2024c16502ce012424546d187a2332436889a49e871b8c7a0ccf914913cae2728b80899316042644ea7850a3a9c2184d71878235c2793c4fb17013c9623384bd089213d21d0c3a10809316e183834b0a1a316c2ff4f238696108a0afc47302bd33d613f8cf488ff) (ReplayFast.packedGroup 6 0x28c2809c0dd1605353680987f919ee22cc0ff88ab080622d46a6843506de22bc27d85230a0630862708c2099ef353467b5013a02632664588ce11bfa22cc64c88aea027404c20484071166322c4565013995222bc7518ea711693a8e07a8ea2865b0cb47de850711ad40460978dfca01f1704181c59704fa0c0a46ac8d5118e22cc24a88bca01b12541b288ba9ecf1a9c34d83808997132c7b38e289a2f2004401849d0ff10bb61df82b306920b2c17649c39a2e03aa114c9c304513a1e2ba8e86a017345c6c84cd98022006c0738cd89dd309ec7744d6780aa359a6d8c27b1b61402601a82c09da30f2458a46e99e1a15cc20584750dd1085e10b8ed09b63099c6d8500782ce3ccc2d08d0ea00b059c0238165089a000c02e4a998b2e2a621afc35f1c910bce02a80cf05e5400e77b8a830bd93aee0998eba9ddf2a0c7778156a00303d468e4d759dfa3f223a9cd0d1a6d1d46028828b1ffa3ffc69b85511aea1d443a985f49fff20147f988c69ffb0dbc6f54ffb8a1a3f9a094c40b0b8e04a27fcc3691bd53eb62b38d008c8f191c28b83f11c6d31862658c609e7b00c40334b3b967606945af4b3b89ba2cec59f8efb063602b45a04b3b96763eb4591819b030631a2595c0bb1e792c965918b2b034a2c927fbc37f16d52d165a28fad83563eb25a2cb45033a2d624f9c02913e53fd67fa8b2303522cf27fac1a3033e2c92325c22103063bda232cb4303462d5a15ac3d706ba3a24724413788ca0ad432581369fcf3f9c1ee4eef806e3bba7f9c2711d7d1bf62ac85930df93fc66ce85fa9d5f09a47574fef84c20a427f6c0cf04653fae2058d150ae63c342f580350e713fa609a80f09f470a247d14fe78d361a3c71f4fe584da3f8e2cd8e0c9fc304cc62a4fdf82662962038cd510512174c1db8071024d3f761f481109fb7098c14c4fd9819e04327e6c4bb1f993f5e1ec813108693f560988cf69fa7102c2024fd18a1a2e0a316c0f504f2098c088862d18c639627e7c27718b5135626a831088d711ac2d9463387b618ca7e6c3db06013f2e2cd8f9518a93f2607f85d3051209625e4c5930bfd29965e482e914c92bbe5dd81d315dd3aa613b850d0b263aa2669cbfb178e07245db42558502334c12a8e589f8f154469b4fc58aea385a66accd505e13f0e30988049f8309b47064fbf935e1dc27dec5050a1a22e27ddc3cd01d93d661e180f501a630ea5cbc3d50816120a2e7c53f0b9d083607e81228417082c1068b969a93061c6a44ed19e3617b2627c28502dd2e4e2778c4e88c311840d68b928c6f04c47684571881215c22fac5c7081239f42f885f50ada18dc7ac4fb98d1e33e46758fb7873617e2678c26919e13ed61ac8de09f67037458c4f5784d23d5a7d0c07f04d2139c55e4f998c6e14f46874f9785e23d0435c4f898512376a7b8c4f1141d365e1e48d971a313d4607a82631941317e20a82cb010e317c18145718ae2285a038c0710c15388e2e0826319c937d6066825f0b2e09cc7d44b95809605a2586c59b1c2515c62e3859b1ea215c42f54aa18b362c122e7ccb10b9e38da2fec6771b2516de28285fc890717bc2da85b7090636fa32bcbf9174a06845e3464f881213c44ec462b80fe2b0221dc4670b6910de21b843b0c5519160cd84f8829f193c3228657029d2a6607a8662952f2a6455081af034a2a5a584c2790d952a760978eb486670dac6fa4209850e05ba07dc0fb0245080e27083070a06170420982cb10b2387434883990d16337435583270212179a0ffc3651539047e0438275023e388c19941fd840607f458481ff172907f610481fd1619080e5d28b1904062f627afca7105d22fb27aec30d068937662ca866298f30f1c6ec415d98f2057423682fe9ea70f1c4464e9d860e0d2c2708e9d1bc13c6609787f09dfb0a2407f8e0d0a9e0edc453812a9de700a4236815c9dd70dec1ba80de9af7102c7798d7b0bd53b3600f80569d8f0a2407f85d308363dc2739c0711ce503967758ecd01ca04aa19ac68f19f20cd274dc0c71f413a0e0b081da88ff088423f4e7d8b8e342a73cc597047102fe05f80d89c6b0dd41bc858c9bdb09dc6fd4337851a03c219ac337066a0e6c6f64a9d81222a7409783ef07e60cfc1da812298bf0fa41f08c5f023d1a562ff869506712ee636286771b352c4e6b2811c961f09f40b08bb8960b174c301420b961e2c4c1058b049c43102c2b98d349bfb0dbc2744da789a231726d1c0cf0d95359631e8da30c7e0e5419b4d599dfa091254ec12f15390f761df8e3485a30f741684baf9a062eba181c349060517a62cb85e89a53038c71045af878616ba676cee319d912561a6849499fb12a42d9454d843615342c643e387c61a9a2fecc6319f234a42fe4a2999fa37824d3c9a7145134462e085e6896f166c65e85b3096e090a385cf190e16021c6884d558b2e30e2678c4e30bcd311e25a82fc98570f1c6b28e9a96cf0d847414b3186ee39f24edcf530d711d9624e852e8daf311c2f346b389c62fe234cc0c71d8919ee270832b054a19ea33ec3671cf1187616c86c28b5715746aa8cf10b55186e07a8da7084518363598c2a864b3e5c35c42ef86963b1c100ce2f084507562ca86d68013002400c80d881e3184c34c80f11ad210243f881d504020bbc192849d0c1a2cc4736460d86ae24bc159849516ce))) (q (q (ReplayFast.packedGroup 6 0x5c00887211e1a1cc23d8c2b3019e2c723d7ccab1f350da61b489c48f5b10241ec8dc08f570db44e247a99cca2dea3abc22d0eae05443a0477385561f1478687e48ecf0aac3e88f0d0f711d16155800b00362694505857b01b103463a284170ece1ec406887ad0e3b0f640c4c59b0e790346068871d0ece1ec43a285d30c1a102420381890f5d03461e780d10ee61d1413888b11d791d9e3a288c70c421d9c3d688b11dc11d9e46a871d0e8a1eac3d7840901a21dcc1558f0d0f5236a43b3825f01a62c2246ac7450f561ebc469c409119d231e3a287ab0f5e1024463871d119f173430648c798c603443b988bd84f239623d5c0d11c461dca3a2c7ab0e8a1eac06887730f5e22be131879b84de33523a2c2ab0d0e195431787a90ece031c20587448ea30f542bd83908e7b384c66c460d883a03fc59840d181a21eb439e87af0ea21d9c3cd840908161eac30687a88f37034439e87af0ea21e6c3d586550ecd1e6e2e682ab0016115400d84450bde03644d2858a8ea31d443d4879b1a1a22ba3cdc7510f521cf43d784090f3522be39e8d350f5d1e6e34387aa8ea31cf43d782ab081616041c98a0b018e18bc3d5473d8ea21af469f86af01a21eb445787a9117a154446383d30f3637540f4873c918f0aac06887ad072222fe0638ee08ea303443d687510d6e1eaa45ec0d10f5a1d443d583c70dc122be06887ad0ea239bc3d54751916203443d682ab0b2a1d447628a0a8ea303443d6818999161ea2070c1891de503463a887a901a21eac1ec80e10ece3a943d78fd50e3a32ec4578f5881a31d4407087670f520ef40688eaa91772d145924217825a085a070c23d0ea21ea4005801b01b603823a8c2ab1e1a0f543d78751047a15ec5058cbd0f561ec445cc3c91b9d1d4645c87ab05563c343d783d50ea122e6155800b003603644d247518ece0aac005801b01b23e2c3a848b38502266a458c2ab018e033c4d287a8915f09fc3d848ad8b9a3c1a44bc5071249213e1e790008ff70f642d946e785960acc373475184ce0bc40668e468a9b11dc2a6474d88ca2a3a23fc47f0b651ab635682ab1e191ba62788d7c8d5b0f5437445df84423c440ad4015870e0a0c00a812d200a177a30cc02900c5005600a814501fe0a0c74a449b9e86126a10bc0ff0b9a349414181270546095c10b82588bfb29242fe870c87bf165c13e8c5a865b035c2b8812f19c2132c0ff889908123e8c3568cf700a209bc196842f068e0f7c30c88d7115e22fa30ccfbd0c322f2445c86958e1218fc71f43df91b6225c469432d825e33dc0288fa301fe173467084cb03fe22642048417073e0e9c2028b1b060a020c19688db11a61d341ef432d865a3ef450388b905961a52376c6711b251ab62cb859511b515c635681330ae2184c028457181ae10242b883330ff115c6356813301ae0b7c3fd88070b8e15c437688031fd6213a376c8010b8e0b7c20485a50b2a34b424e85350dda2f8c63582451b2233443fe457181ae1ab409987fb100e1c5438884090ae237047fe8803074a1ff42ca8d571ada1d443fa47fb80a21fec4008ffd109f16bc3fe47fb84e6213c4018a1706ca30243fd46ad81ae10242658ce105be35a435688031002345c1e58595115a201c20984cb08660d9434987fa915b3384204853516f51ab63568ce11ad2234c265840914b210cc80688c48d5b1ab42654897981222ea427c5951a5a1b8c67c8dec900b042c58145358b8e30da196c8d7117e127419685348ebb13144278b7a8eb70b2c1a885031dbe353a3a6c35103fe22ea30cc2771b410f7e28285290bee04bc0ff80a50a462dc206bc3df0c32035c402874d09962364356c0f10b2a31ec734461981ae20141ef874d026623640288fff186a0f44203842b913a18ea1efc8b101af035c44b83df119e1d342158051048a2352215c3df119e1d3446c859501ae225c6b688c7026229621efc0d70caa225a06bc0d7025e04b4467805101fe22ac46e85d3051210ac1ef8595115a2362215c0d7025a09bc02843df85e21ae4194c85b1ab9035e3ae875b01ae0224136842b119e0bc436286770d5a0a5c02840d7917a035c19488cf0c32101c36683df139a267c08589de86530ca46cb8050865322f42158329119d10ae52c88bc8653035c19488b307a60ae41c885510af6329c46c432985be10ac46c83291cd110ae11e842a993316546eb8df1192110ae1ea857b085522f646383730c321a1c46746ad8eba1d6c14180888c3307fc26588bd0596104430c442b88560e4230cc74d11b20f3c2ca86ad0d4e18643718d911dc2377c74d88c697af101c44e48d584be2f7245ac5971f9d22c64028e91119d22be16583490a0e2f5c36e8cea915b22b42cd8fc1115a166c3a688cf196e384c40248ad91ba1d3446788ab84e61d3e6a982f08e9b1d3409983d90e9d1d360288fc3115634fc338874d052d22ae09788ab1f76132a455c0c7019a033c44b88c7111f15ec664474d87b21d343a7cdfd1d6a296421a836511a91d360978133100a09c402844cb9d6a326475a84cb115e22ac52c88ad0e9a1d3c6458dc5116617d444748ab9d6a22d475a8d4d00a2132c4578d691c4622ca265ceb5099622cc27085291e4d132e75a8d4d00a2338445884090a5203c43fc81ff1156141c50388b50b8e2e0c26585f09a9b3ad46a64a31819e) (ReplayFast.packedGroup 6 0x344396835304460ddc38d8f55093a378435c8b7b0d1e33e409a875b189e1cd21bbc22301a20504393872d06a60da64e68def0e41088e06881410e4e1cb41a9845101be0f1c15584450e66108c35c86bd19f21abc7028735083616546f28dd71a5a1c84248871b044613d457c8a5b1701088e00d82ad0022039c2ca833b1a5a1c6a0a0c1410e66266c3a987208283050438c82ab0016006c1b489a514160364131822317b90da60a087190e42037c13185590782062637786e082830504390818913361cca0c4c1410e42101c65480df01a21cb41a787350a06062464f871a869f114422685211df1050606f85a501a20504138811f0e3509c60678fe68313169408fc11f141105062808ef91611047e0998e2681bf050406f834f023e0344228844d031209c428e873503121cb4281800b00361d14508872083130aac005801b06d21c6c1b78deb0e42036c3d840df869e047c1ec841701be0ddc2f481890f3117a608f834f0c1a17a4308c1331bf918360998ce08bd30d3c65d8377023e3f843f287df05561144222840709ea13840998eb5135a2da2293c08715bd0dde08f834f06ee17dc0688451089a04cc6fe851d1fa10fae0998eb486ef047c06f834f01a20ddc1a683490f120da43b8437781be047c1bb84070ef60dcc07a80d1082210243c985c1060e0fac34f86110e0a1a441a785270f120da43b889af077e3fb2293c50319d60e6c703437786ee037c1a7811f07b2034421685270ef60dbc1b58789092a1dc2293c34f0e8a047a1bbc34f1fc2047a192c417055e0ddc2048e0884e30d3c228844d0b36148458240df81a2021c138828d069e03d461a86390c8232ac38680df04c633cc08783250dd5037e1a7811f07b2105c0a080df0312005c008809301a21144226852705162bb43f240df8022113400b81410126047c1a780d10556002c228801b1e1a10246d480df064a149c1458aed15b21dcc069876e864b047c20b871d069d047e0a0811f069e1c9c19287d919761e0c2f4826d0c1a17647f987668c1b32ec3c187d11ea21c9a2f4c11f069e0c947f187d8864b047c1928141062a1c9a192c11f02820d3c3b387271d7e0a043934141823e0d3c0688451089a004419285e90f060a0c65d87d90a4e05042868b0f03d21d022f4c5e913b604bc670844508a2404427a80d105561134201851d0fbe1f9475a88d90a0e138460545e9a0220344228844d0bee1474808860d0a1a17a2306c347069a3f5c3c445e9825e33842228451202213d42f4836b1fae305c3c484e10f2517a6155827d0e8617a42df85c10c1a1e4c20382830f860acc5ff47438ee21e843d2828309c23002192c34f01a2114422683250bee1e8c3cf90110a3a1434005801b0e8a036c6708aff019e1d0a3cfc0d1069e047c3cf83248f4703441a7811f064a04bc3cfc59704e61e7c71187668f3f36442d786210f3e33e43d58e670f910c961928b0d069d0c9608f834f01a2114422684450fb2404409787df0a3a33843f284f50a0e308208fc34f023e0c946cb80ff01a20c1c3d18b0d0fbe1e640968283024e020c1e48f171c5e3bc23d1cb0d07bf07bc3cc432587be034208fc34f023e0c9444f80d106961e8c65d87e30f11227e068834b0f460c9444f87de864b03441a587a3064a37823d1c0d10556002c228801b089a1cb43d18cbb0a3a1cd464a85030e6622c47868a1181b6033c59047a38e5a03443d187350a0e28423d1c72d069632543d14a1181a2106c2cd834b1dea1c6c1ed8cd8823f0d3c06887ab1396047c57d8a1115422c262868734942303441a787ab1396047c55087ab16120f1479186b90d1e284257dcafb1dea1eac5508b09913e1e9a57dc7ab15f5047e3d589cb01a2140408f8afb9dea1c6a08fc7ab13960344228844d023e32ec293411f8a023bd418387ab023e1dc257cc4e10e65276e5868798916b0c84567489f810e14341408b128fc70c1c08fc0f5023d1f86139889e8de3140c37847db810e3e3a3d1c5970e321cb445882730a06276c78f475184c634423a1ce230f851bae06687510edd1a167468ee8892f330435d434f81a20c1c2268011092e1f341a58de10d72318c34786851dd21cbc0a0834f01063b5c14182890f1622d43f1434f85560d3c78b87a30fb60db425c8b3502c21d0a342c0d1092e1f341a58de10d72318c342812d1dd21cba342c0d1092e1f341a583770f1604d46f787bf116a1f8c763840b115e1f8224bc4970f1604cc34287db14121e8c24a8a590f7d1a16099836f1c4e29643d183490d09125e15582ad092e1f6c1b78ffd0f7e0f0c06786eb06921e8c1eb8d1b05f61f84027826301d2188c6558c4d022a0c747f646eb9ffa1efc067800b0036036c1b782ab055a1a1457d87a3025e0f5c68d82fb0e5e1f8402780f504c61baa342c2ab0016006c3df80db019e1a1224bc451088a14a450487a3092a1efc4cd87e109ea098c24b463781fe18da576c50d04fa2bb2579c5590f712a5e0438af2939b0f4c46ec40b0556002c00d88dd07191f760678af88f771eec2ac87dc938b15643d2499f8fca1f643e285950696156466648dd91ba328a4cdc2ab0016006c4d28a0b11bb160406c48d9825e29644d648d786de04bc27f48d5934a288450548c7855637ac4d78ac68ea30aac06380cf0ea21f120a3c147152d22c6155800b0036)) (q (ReplayFast.packedGroup 6 0x11740ba8c268f4b10fc4fa45658dae31820b5c56502d51e8e5ba8b6b063a2a523d0c143049a3d1a2adc46d030e1302108c55b04211e7e2628bf68f3b21446c4476f800a2bf2218c3f108611d6e1e18a0c8eaf361c2f341fd801207f23a9c0dd1cad1d1646188b70a0623223a0c74114491d0e0858a2a8e83042c4e9473593a6290c1bf8a348e670c84511443786ea11e2015c37507520e7c015414f829e275a015c3f71ede00ac180414f821628b209dc437029e04ea396c02b07ed1c7605a842c8e17033c47b45618ac2156c46246fd912a156444846eb805a3baa1d0c39f07411b5e21f84410a3d0efe1df885c8d470fbc19e46998d322b24603831f18191a6634c8c19063a2b5234cc31b1169093e128824e8d271b5c211446b81fe398a1c0c2bf1c9a11aa111c559070104de1de8222804b009409b462787863fb2306c13119ed168e2cd87fa840f081c595459187863a620c0c1811e5d161e4fb80928ae3280c049455d837a27020e0c1c11e05136e03a84da8a4f271c04942d19392024a154c2a905a114760498bae86ef174c6c7435388261a4a1a7c3ef1ed50c961a68e3085df164c5c6412b879e39ea092c10318b1037e019821f02ad036e01884870d461ce2037c41d080a0eb4092405d8286001400b806f00b903465678c19035a2e9a04fcd51076e348a04bc28301223b5a049c0d101be027c09580df013e025c04980f501b60bbc3c983251fe61f0a192c3cf055626940638f9c85df037c04f809301b60aac1bb8f75013d036e30987828127034406f809f012e036c07a809302561f4469787d884ab0a04385409381a2037c04f80db012603d465c859102561f240f586630e81082657987d0812714a41a784510a52113428e809f022e034400b8011012627c454b40db812e037c2d28455088a036c7ef8584823f170412a40db81be169408f809701be03441558a0b0016006c06d820905de1e7406781331601082616582ab14160f3c2088349041204cc4f68b7306de16541b48b8f0dc634b2104c00b0036036c1558209056604cc3ee42098692169422884450f8604cc10484f50f763d546b5420982660dbc5ba414187820dcc20882cb1ecd025e1048141012e027c06f80d103de04ac3c1421d83de1e0a104c141012e176404f811701a2102468d864f0ae23c24654836f0ee201fc1a488c68283037c04f809702820c940798d1b06de37ac104821d04f2360c75f879c843b1e9c2d787c48413050404b836f1c060e9420485cd088a343c7618c610be1050604f8117051a3fa406f40978282313c04b809f01e2037a0a0c09708a2113428e809f022e034400b8011012627c42934097813e184c0a0809701be03443c185a508221654504899b0ee21dec1e782cb06e634cc6c84141813e037c04b81411b6a1e220a0c09f01be0f1c06883530c35025e06f809f012e0f1c0688d190d72318c774409788a21134627851d0282025c09987d8828304cc3e4409781a2140c1558c0f013e2a5c04b80a315ae0c7460d412b810e3d4a04fc09f0256050406f821d04121e0c38d87b9019e002c00d80db079e2e8c2ca80ed0aa215743108d3f0ed6216c338826f047208d47f7816103e61d5a104c0df013e04ac0a0821d0e361ee406780ff0b9a0a0c12b81f304121f642c983cf01da188442d8e6a843b04ac04f80df0fa2087464587b8843b04ac04f814101be161c2d180df0282169410e45a3813e04ac0a080df025a161e2ca87d101fe1e0c1318e230fb20a242e9826f1a720ca433644bf8ab2215a095c14102560e9c0978dd1028212fc068812f08a2113428e89f1170512fe0a0812b071b0edc70943778b2a322c3bd89a50d32282a095c141025604bc6a8412b828203fc192841d01be16942d183bb07a204ac0978d2518621e4c3bd879904da1bf2095c141025e037c2d28141083a168c1e883d7077603fc19280d1186209b409580ff064a388c1bb412b88221f0c2ca87a50fca0dcc28682cb0d521c1c5e4409f8282027c09543698b2a1a9a04fc12d013d0cd665182250719027e04f82831dae020c06f85a5043a085c6a38e1301be0f1c20f80d11396267c21186b90a1a0cd210ec0ff1a4a0e9c14182ab08a2005c38d821d06d1027e06f8283025a3b5c69283a7013e1694226844503d207bc25f409f85560ab417c809f05fd0876306821d0b0e0e3210ec21d03c63a52306c2ab08a2005c65185879da6078c0cc43698556002c00d80d90b0e0e42111c0cf0c4d04ae0a080df01a204ac30682230f321c6c17886b919f214341b442238256037c30686eb0d6e1c6c11187e48e37102c46746eb81be164c06886b70d7233e43f0460d8256037c1e380d10dd618343e246eb81be034437585931f9d1bae1e3877b0c1b2c5c79143778f8a322c3f243698b26356c2ff82770f250bbe4e2879c84471b1433b8fda8257174c14480ff01be0f1c0688e130c0e0edc280812b01060bba0a0c22301be050439380d106d20ddc39945e98a1a356a1bbc3c70696108c35e86af1bbe154431780c7078e0d2c21186bb189a35bc39086b90d1e0aac1c88393074a0f4c1f8871b1c7e140470086030e690da6393834b0e4e0f1c20883770e6a313c1b481350e36165435b89ef05963ec21bbc00b00360ddc38d89cd0e42036c067836d163d0dde70087268447050439380df0b4a) (ReplayFast.packedGroup 6 0x314c62b885b0d5e34fc11a8d051dc2081c2a584991f0108de0e8823712f225c417886b918c6216c2ca8c3510662ee44be846b03e628b211bc1d1046e365c4b9423783a2365c01281d10b9a165419b80ff140e364c13789770cda0a2419441d183a2049411b8024864b049406e824511c203345884237881224ac2ca83cf125208dc497832510323c640ff890f06a6246a192c5951cda39dc3578d3f0a0634b46eb8c91123637fc4874237881224ac2ca83cf12520ccc4878535093a34b41ab8a3f147a1b8c60a836906ca0b2c48d41d1824a24ac494892705e229d435c86bf10d2216c67c86d9024a249c49483591256165419281d1149224ba0e8c46b03e608dc11a81df00a207443414325824a3fa440c42a986a22dc2012c025055225fc4bc82631c4632944c088350c3a0a24270812f03fe3b5c19289608c3b25fc1318ca5106a388c4fb898085530094154897b04c616547ba8e23106625f413786ef1a710aa601282a90c3a16545038d9304de260c377c66d10b6290a30ec613106d0aa615480248647098c6528e2310710aa613183cf0b2a364c137866d0ce2315c377885b1a7e127c24e8239046a3b846488163019621ea09ece2312ed00960928775125624a449683cf0b2a18744938afd05e2329c1ac862f027a138435c86bb0aae154c53a8c7900d6032c34581e510d2124c33d80510552042c0a88323004a2e9230ec125125624b4494861d024a24ac2ca83cf1252206407a827b19f6198c61d863b01961abc69f8ce91a5a377c6488239046a058c43dc2070cb6187c02b461d83fe2a7448d861d121d1e8e5cc8e0b1dd10c960418324866f04944938973026a0cda31bc8331f2e20e226ac4e501ad04960f7812509aa04c41418c31074e18dc052843489ab049426a8409189e04cc75d852317061d163d1850d0a0a257a26ac74509aa21ec092494d8a46253c4be89650f460dac1a68b7090f704cc75a894d10491fb61408c5e8e8b049426a82df02661d1454a8e4116d61fb41b284e916ea0b9418d8f248fdb148c5c187a30a1a2c044b1811f12bd1e8e70d897c8e8b0b7c099807700fe1d141b28b750f460c7c7c147458a462e0c0f1874484070d3410144d5824a04cc14285d31d4e32e477c83f3074a168421a836518a20962266c59b1dfe1332092c125042e07bc3f682f10d7233e46318125189e21ec52484d4918702d40558ace90f72bcc4be47ed92e220c407a8125189e25dc2cb8ea0824b1fb409283c905e21ae435e885b19f221ec69f86af15762b2243dc87b19761fb417886bb03ca0f240f18e9690f707bc3f682f10d7607940f188c28fdb25d43f68cbb12ee09f42cb887b16991fb64b989750fda25dc13e85c1114621ee3838ce90d8e2c1a3f6c9f7024b049443d82f10d72318c58b88b909ab33ec41c41e599ba32ac7ab83e91d5d0496206887b0ba60a1420d82f10d7632ac35c8c63162e1fb465c8ef90756145c09284d5080a03cc7ab8cfb03ca1ff258bc2f10d72318c54f47ed90f617dc17886b918c61fb2461c8c5118629d4734487b906225d407a8d2f12ee32ec4b9859503d221ea589c3ef07fe17ba587c07f1cfd25364a7831512992c2624085ba90f7198c43d4b0783d221ea580c505106519d6722867495ff3ddc47b48fb84be098c47d45e9925a24ac48d85e9125d2bf632a88e095f72064078892a946b20d451a883895f33f6c4c14af3976220ca577c2810d95182e2cd860a95db2c340f6892b194e05c41248bb295bf20dc61a892c95b30bc435c8c63153e33ec45788189593260c65d8fc908d625fc0f985951bae1c0443e81dd1df92aee3638a4910fa07ac4bd47ed99f620cc41c8cbb106a29d40f487ec953f33ec41b4a979e821bd252dc27d17cd290e11a81f308d528d62c98c2e945b09bc11a4a1184de2f7a506cb151015280e6d489788b6f0a042db49f98a0a39da4fbc40d13ed0e361c68d5093ef174c3fdc0ff083a0a2470987fb0a9d27d62a884910b4527c64f889f5174206bc54f49f5835606b455d49f195a22ea40d48bf489b7136c12749ef87960d4a19acc730669178e28185c109c20c1c7dc86890dea178a4b7c5050a0e25ba30ec507193d145628a861c8dfb23ac47188b911d115862b086fc93b729c45d2817517ed274e5608bf9034e2f1a04bc12d012d271e2e689c6939b13bc7868d3b006a2c1c39c49cb80060034040447d807a11f476549c98b9a096a46cc2af11b1271e2f789c587e6096a4e0c2ad055e0cf404949af867a229c738833e8e5b1cb417c49ad9d1e056a4d2c3cf1f3d172620585c90ad617ba46cc2ad11b2024a463c0f520163f62009c013118d267e1ba8fd291b30d9c19f432b86ae0acc19548c981ba3ada1c9c40b0725231e0038080917f00a40ab48bd860e3a2a45bcb7716d20b945b748b584422a0a458c04916710ef61de861a913f03fc12c48918dae31f4402c5230dae36ca3a8caef183518b64028a94873309e45a683990b82104c07a88bd0c5a18e466e86ab06321d4242ecc4d0b21167e2e9859e90af04bc670452f9b3e14ba428cd3f117e3c72377c6ef0b590cde19b883082070664738810308091fee1d58e728fcb0f6c2cd89f889a70eac2698d3a8fc70a0c15147df86c613a23eec0ed1a7e1bb23e2cc4907b911ae144846a8f7714fc2a083008f6309dc13a882c8f4f))))) (q (q (q (ReplayFast.packedGroup 6 0xe41398d2101a900e601c826104e6046c3a782730b2e23047b889711b2632746fd4039823615d41398d210f661edc3dc85970b9a03fc7a481fb19ca0a4c7d483e90b8619b433780c70196032442d8cab046a3e6c08881f30326230403d822d018a272432d8155032a00e4000411b84e6388c3a7897481ab37d447a407d80fa0354074c12f14b103961ba86d118ed035603e8369161a215c80881ff12ca04bc4a6874515f2185c71f407d86d22c340728d9700f902e66ee8d1480eb173407f8f4900e901f62ec877312ee3454063857308160f543ea87d70fa601d44818edb04be02e41378293064619b43378671072e0f3442d8cab1a7e08e408a80e902c2058c03d807d023501d620e840b01fe0dd42e684051a2a3c3401a857307aa05ac29280d50e7231d43688d3b08ae1ad4254801d0b7201d410a89c8827b0d5438140e5961a04f407247af806e0bf226fc07d09bd04f66cb898f04c609bc149866f03ca079c46840e5961a0da409e87af106a0f5417883c90d761954655868b19ba241c485826301c920d64c789890bd2240a3d7cd97161a0da409e83d506ea10744c7826317ba08fc02487af176d04f609e89829027071c5e34693838e2eda072c0e504c61a4a2f4c0cd0bd11be619f80928d270d6427086931ef6367415886f8856f0adc1c847fb86b219d469c438d89c20e32242c5cb1a2a15cc1ea83751db6002405e8dbf1a7612142d947e184be098c4854123874e048a3eec4111c851f16455890883ef03d40fb8c348f7f388c41f477980fe033c3bc47bd84e61ba66d286e905291ebe0b088828ef31f1408a43b7874e0edc2d9477780fe0454655866f1fdd1dd60678b188eaf098413180d68b33097c130889283ef1ebc31c416b8b9a16640fb816a8dff0fec1fe8d8a89170ee42458b948dd319b41f48cce8dc332d41ee4425884a0e12362c5fd130d1b0e302826d0e911a5e28b8d8c8cf30984131832c8adb15b436f410585960d240824677989a0f72339c0af013a3b5a330c0a10c29191e57b8b5306fe2d7230ec2890a9d18567098289076e229212ec28901fe09722f5cc511f9114864ed8386889f191c04983d91542174c28785131b820fb41f9844f1e923422227c59b1c26191c04983d90836168c36f8cb1001e0064073851c88972a8428b80930ba6166c2ba8da917260fcc7a48376864b112c2274291864a0a42260ceed0981113e22785208bd309bc1318d391f4a09d2299c25f04c6204a298c25f04c6240224cc4091c72171c2ba84c70b4617ac11f861488d7338405a8a16871b0d6429943698786033c3ee432589c219bc3398cdd0db2341c4fa8530864719e4076427589c21d5a0e8c6ff0bcd03962a88d0681471bd42f3408d804a028c0728323106a023413a87bf0f7a32dc4b98ca51eee098c47c85f512fd023619180a301ca20d461a86410e1a18e465580f5004a2604046839903a225fa191c0e5024a0c8c09a80a3004a03c441886b70d8a19dc56c826f1fde329c37487fc8647028c072802506463dfc137832486971764327832c864b0a5c1e785290cda19c4631885b0d5e34fc61a8dd70dc203b4648882f0b2a116c06584110472058423e836f05d628ec64c432386461764327832d04c20a64336867118c61abc61a8fc714690c8e19189831af220da072c34b0512174c072802501460c944b987bf0f7a0bc435e8d3f1da21e6c47c8263198a25fa1a5c0e5004a028c192897311562602192c325066e2602192ce23113225fa072c0e5046f0a241c68e13076e028445240e5804a028c072802504de08dc3308976846f09bc1e785290e9e08dc4ae8091188233e41778bc90592140436142378b2a09bc1e78236827b098c3cd813c81cb0cdc44c852906de04bc0ff8595079e09bc072898312c608de2868ea90fc21c1c38486af1a7e33a431f85a901da324473c86c71c7e116c11b40e584de0f3c13180e505260b7c336867110b61abc69f82391a0a16a40768c9102c2155c11bc0cb08f903961e782631c460a4c4b2894f0cda19c420882cb0d4e1abc69f89e51a0a0bac64840a3804a049449580a31032039411b813515f508de09280f5079e1dec3bb8f7f12363ba413d85950c72198c61d8cab10d2033447081e100a23d5c2fa892c81cb049440c83cf0ef61ddc4978593050230ac72c89270c76190420b8d3f0e1a2f8449685cd0c9e102468d8dc1121e0e7c07288e11a6e17c462f84eb1236040c70884010ada347c1b18f0081cb033477040a3824a1dec3bb8025046e0da449385d30512039434b838d1c1a145c1db891b114a0d2c0518cc50649039611b8125004a0da449382890ba603fc0728aec86d308dc19bc12f071908de092892b0ef21dd44978237124e0ca617886bd1a7e1abc35c8cf910b6164c1e7827d194e3b446eb8ee1114608d4177854b08b603242e2843c846f009444c8125004a24bc0ff85e90e0e33a436381ed10d107463278f9b118902364b988351b6e2602026c08d009900961b481d1065225e41e78025046e102419b897d0b2625f42098f19025e07fc4a5895f0a461d1416587e113d6383a19bc369004a0cdc11b436983a20ca43098832865308dc0e8802506520da46c9866d19f2292419b898086d30ca40e8861310690ca60e880250bb20f3c2ca8328866f173420487fa8653364c137866d0ce2) (q (ReplayFast.packedGroup 6 0x55a0bbc40102ed083e4e086b083ef174c12e41db80421e9a0ecc5d51e6107460df864a83271adc01c400f8b4a003a0c8c39b087905e62b98b9682ef0fe41a7416b88361cf209dcc850601043e1f1862081d318fc00c407b8072101c1e8889d0dd900e61b4800f011a01ec074803880e303fc038407b801e00e408786131ffa0f444218d930cda33e4524884b00f63222087c0391ffa184c01c800f10862124137826304ea0a541f4866f195633740878e9b1a0d046e1b28dea80330c1c00c40c59426023201cc0c5001e046c01c813b1b6e34c4408413b8072046c062800f11fe20f412f80f504f2328201cc11b1156046c0628369001e023401c883d01ea09e472c86390c8232ac38683991316102c2c0852509e23e6c466411b818a046c007884b1b7a2632062c0c5083a046c01c80ff02760bc435e8d3f02d63b4400787c482d717341b4800f011a102c1ba85810a4a13ac278810304b209b466a82611156236a09dc369001e0234205811b007226346fa827311fe160429284f1119a098403f86e8818b046c062800f131a388c4c541299f321514293411b823600e411b82d104de33541b4800f011a097c131813b14261db4094413b996e212208dc00f023620f41b4808d194a003c3e587cd0072098c094898a8237003c3e587cd06d2023401c82890616262c13180ed851209bc5f340399b2e00e40078613107903961448a108073365c01c40c5801e22ac4578996817f30cc6bf40bb9c26185430e85a1012217aa01cc03900a709bc144866116c900e61b4800f004a26347118df51316284c47f400f86d200e40078053017e17dc14683d91b820fcc1f88ffd0f5a09dc05d828b018a15441078a9f0b2e18ec6748d5c818b03d4652826311f6385c2cb866310f902fe1ec8dc107e60fc43d68ffd017e031413188fb1e92260c3e185790ad2340455040bf818a0f641468dc107e60fc43d68ffd04c63d244c187c3017d0316652828d07b237041f88ffd0f5a1c8438f88371072098c2cd8e370c0a143c289826d017e342440580cd0eee079c3fe40bf8b3616cc2568377096d02ee711883680a7014c042800e817303346e3408594b201ee05a8dea80a70da401c800f00a601ec204808514062bfa042c07b142e0d947278ca504be1e8c478407b942e0d9420483331066209441783cd00f620e42cb835280f720941e68e39093214045068dab1c7d014e007803906d202e403d80531ef101ee652826300f6260a029c0f507b2105c146859b19b23f94652826104c625ec56f87c1160a18ec31e85010c9a34fc674865300a615a42bc8e5f0f46258a029c1fb0b46131c248823f10fa198c0b0839703b2076c118817902ee03b404280bb00a604ea05cc00f00720da4419883704c6388c41c859b1fc62c1413685010521003e00780b9017e3c3415583d50ae6340c2058d4b1a2a284c00489cd0b9a35ea05fc00f017200e41b480bf018a36f408d40c581ca02fe1468f711f8a064422581f700fe09843de8838817300e40078369017203140aa8d151e1a00d42b983d508163b7405f85cd051a3ca20aac57308163852062c0b902aa0394062883904e605aa0aac0b91bb609b40aa816b018b031457f416b9066202c1ac819282ab02e46ed826d11ea370c41840b982aa02e40aa816b1b7a18da0b5c5c719a2376c1368155196e20cc1ac8675052d05560aa8613107617f442041558b8e33442e38e390b3617643b3857512e220c43da80f5186a318c336815504c217b446084f302d6397c361895c82ab376c136828e8093166c55087e500923eb2073c2150b7102260498367138101261ea8577095a16ca00cc3490965003e0448039009200646de800f0f36098c0aa40d583ca1aea00cc039011201240078019194a098c06a898e80331efc420400f851a074455085130a2e0b442cd841b07aa0dd425b85670aee3404007801901ce0ee416e8ccb03da090a0e8c2d10b36106c1ea83750af616cc2568377001e0064073851d032b145c5504193988a3782024c0390092064c6de8193032a195440741958a661fea0c9c1930a6232920c9c83b107e17a4406415591562132024cd970c26022401c828d026a20fc1318f4507aa0dd40aa823f0fde01240b08b3282ab20fc1318b4a8237195440540e590623ddc47a408986d200e4146813516be098c04440c586b228a461a4089906e36f44ba407d9a3a03b41f481d080730da403e803910ae404403d812f0d9a07fc42b90110b2e09cc7118089018a097c48288f3181223ba062c293018a19b4066868f120a23cc42c88ee811304bc20e901107b2215c20380ff01ca13fc36683750bee15c40ff857b066a0e0c6648a0b088e0af406380891f52136c33c80ad038501ee71185fd12f500e603e88ab007101d638d8074807303fc1b4807d00720f541ba841d00f6046c12f82610a621da43b588930b9a102c2b98d151e1a10142f98edb0ede00d427984ed017a1ce469d8f050621046e08d8038818b3e9c062411b8b2e09cc7118fa9018e033468a890080f70da403e803900f6098c3b3807501ab098c362875703c2324c440407b83f600e42cb82731c4633941498fa907d2170c336866f018e032c064885b1956345473c8235027204443e7819300f6196c0b18000818b339c14983971b3100e61398039018a097c3a788f4818b) (ReplayFast.packedGroup 6 0x3c6c669433583663a12198c17f1e5d0c8e0e98aea862311e46688de285df02845af42e3966e3bc216ec53b1c510b3e295847a859b11cc0df89f2853b06c4453429984ee2fca14bc4711c3d0a460578b5e851b31cc7af4279839a2fea13bc0b516bd09be18f8bf284c73e3440a416182c221aa130c1d317f5097e7af8bf6848f102478a4245869a0d5c4a2423981422baa102c19f158101e603c8934829313844104115822a13544c3411589ce13844654113822629f2029c0531095044e545837f1525039649f80f1104103666b886a50d3e18d437d811307d2179203ec3070a060d3420986ab0d221c147db8330807300e40cd802d01b21dbc693807c81b304540168b19019e036404289031632033c06c80850002238c0f788fd1a2a23fc2c98b5f025a27e440640d980020394470407d83362b0406c807c822b00e40668b190336349c315407d83362fe42f681ad00f903667a58ba5033e0912060cb3b16b100b601c802d018203947ef89011206066c0f788fd0a0a138c5fd8bf90dae320a060c02d0002238c0428114805b052401c80cd163208e43b7819b03d200b406c81570182091c5d2820517b1091e06c812d1d9d00b60cd802d00662b045d281ad033e2fe4122c659178d052601c80cd163208e40cd8001126a052449884e309f62fe20a4c001019a2c640f6819b10d605245d280df17b908e604280dc846301fc55e4205840a052444087ef19ae220a103c5cd05063b3c6928ced074e15ac76d41938502190c3ed418989ce395203eca21174900e601c807d02c709ec05c41518502368a03ec03900fa00040a8831515de031c06680cf11d203e668a88e080fb00e4000893711d6033407c89411b62250c20485cd00f903e60008ec111d502e65ee829d17cd01ee13f8d54807301ec05c80f90072203420e876b01ca102c5ee8d591e1a15cc23a84850bdd00e603d80b901f2058c3ff803917ba38840ee824682c701ec05c80cd0b9a0a0c07f825700722c642e48c2881f33f7c07240b980f6000402880f911c6000447580b9022b03743ba88e08173388400088e707a21024000864f017103e603d80cd17ba09147108fb281db1414286891e80fb17bc58c857301b901ee03d807d01da078c3ff40ed81da0a0c52d40f797ba0a845af40ed83c6234203ec1331fbe01f2072c12501ba1dd2051ccf90de101f6464812480f7054403e80a30002238c49a89370b2e0334000827d01ca01ec48e8ce90d1a1b1c43540e58b2e03342e0827d0a1a38cc03d87051a7e32ac66e8b15022a179c1ca831f02c5028e00088e30002244449a89370efa1e041e680cd0b82347458a80a301ee03e431182cf059a32ac66e8af1022a179c2aa855f09bd028e209859701c901f6000807d1012208441185c10eb620647fe881d021e046c40b407d800201f447488eb0b8207fc80888df11ca0d3428184e11f72028a03ec07d01ba3b2203ec07d01da00042cb81ff025e404436689231276245c1e6835282c7170470e85f907ce330438240ed80fa170480880ed09c22a5c2f3410f869a178a076c00103fe04bc366891f0606244a072cb15021e347203ec001128601f4752892e80fb00044a18001019a404449e84071e32246427083cd00f902e6472889d0e0e292203dc6310e0e3fc203cc4e11261014e42688470fe620b201cc753024900063098000801f045c7f440019b2e003c05c8039079e01ec3ff87230e4a09842ca826f1a720c8c0c4866d0cde216c6558163046a032c0648261040e196c000807901f20442007c05301fe064c7a280e50d7a34fc35c885b0072165400740e581721d5c3cd405381ca014c07f80ed04c20a6407681fb0461003e2e680b9001e3644137808d046a267c0f98e7104b508c601c859500720f3c1308dc70ce234fc6c886af185e341422d866d10b619bc1378235040e152c32e85bd03ca158a076c03900f616547a280b9001e234413b8e2304f2035c04685cd133e39c44e481f3046a216c3368d9a81cb365c072823100f600e4076880d1a7209bc62940ed846203b2072c0e5046302e403d8598817302e4118800f14260da40464231847208c46cb825f007201ec2ca826f0c260a5c377880c847308c405c8d970072097c1e7807b001e240c13b8a0704f223f4046840b062215441484231801e0a340a8c24517b90396072816d0072165401c83cf00f634e4137866d0ce2314c118832310b633e43578d3f1206032c11c8a491b5e3244177845b05c611f2072c79b00f600e469c826f0cda314c42d89030d8e218a05ccd9705ba02e401c800f01ca098c0a8807b03c2184c05d883e82a309bc146824910a21bb2072c2dd017200e400780e502a216541e78d3904de19b4118832310b63652072c28d049234e413788510ce102e603d853100720f3c0078ca501720a3412280e510190b760ef800f051a01ec01c8249066a098c1a782dd03261af401c826f10a10b7616e898e869f01ec3f088ab0a610cd6146800f04922f72188c4f10a490c2e049809111b2161a16ec277052e19b467c8be110b61b1c44042bd8b8233c20b1c16304710a5615886268527033c37042918b2a315a147c3c10ab2109213ccd911a7e19c46cd427586d60be203dc36900f6003c04640e981d218f2139c4070665097631f8cea84b30f445eb4231852620a461742158bbe))) (q (q (ReplayFast.packedGroup 6 0x1774084867e81df0bc435c8cf907920b3c00080d51b9e03ae524893a81ab000407540b1845a3d8c11540239aea008c00082cf00a202c4062c687018902c617886bb0002035401fc3c9007e22e417886b910b6165c09c80010f220ca201fcdcf06b5008e01182cf000200fc7e28075016203ae343892e81630bc435c885b00021a1c3638868807f008c00082cf00a20bc435d803f016203560f2894281630f542bd82f10d7632ac35c8cf910b6000445c827d0d8e165c2ff88710bf61404286823f07d2248c03f810d018e0e44689822f07de0d7c639403f85e21aec00082cf00a2112c00082cf00a200fc06a8942807f0004167805108c20bc435d8c4d0c4e118c15280cf06e61af469f86b919f20f2420780b104d21e3413e85970bfe12dc07586a70bf6142c284850d007e170c6fc40b1819e0bc435d8cab1b3a358c35c4023804602c426940239aea008a058c0b11f1201d42ba8459047e0b3c207800107920bc435c86bb0d7a313469f80ef127a24a42cb80cf0c4e03ac25b82b1009e1d2c48940ef85e21af469f86bb189a0f242ba823f00023e5c49780cf0c4e03ac158804f0e9603bc48c40b1961a008e1e482cf0002008c49e8dcf1275008e167800100a2008c13484aa8047107c00f8b5f0162008a269c2f10d7a34fc5098d91004912ae7cb894288b307c4167c1ef03c635d404bc41f012d05f6294817c848b077469440fb81f60912153c459059d0986092826083230a9c0c8447d89ae1e821d8c17308f9085e1d884d280e3107403841d983b212ac2dc4097842e025c0f184d489b71d1c74144d583d20052260c26916bd025e09680970506148c339801f04d22e0c4b78f34896f0dcc06786270d4e0b8407544b38d721aec67c8cab1fba17ea256c0010f0512660008822891f000440d447f8002250a23dc23f0af239d2230c2f1026e1aec225c1e5125903561e480d51a31112659d8b80856f0f4c15b443d800220741308817092a076a149c0f5052510ee726860f0b690e2e2a385b4831301fc0c4438396063fdc5c2435b800224fa1a7c00112450cbe000893a85cf0004410427781ea09da13cc3c3019e03aa13bc3c31b12033c4e14261800220620edc001102906d6220860082fb03b444b416d8a0e1b9a02bc6dd1c7d00ee3458cdd1ef5007e177816d000607c4538827717e605f45fb82eb15d600ec0b6801f033606fc5d289db03b6280402b417d82da000c0f8801f15d606d45e38f2f0d2505b6177816d176e05f45ee416d95d6098457580030002007c0e38bc7036a0d4c315805080470d645f9400383de008c00f81e902da2f1c13c866900062e944ed809903c62b040cf838684f3007c01181e902da09e45e3416d836a05b44dd427995d609e40f48f330045073e1e4888c8047007c5db80230a7a073a011cbb7003e008c0e7c34f17f5008e00f81cf1e36008c5e341cf95d6007c0e78be703c60a142b24057803e3b3402b8ac1004207045d241f5833638a2001c17b037e000a0b2c16503e90a6621f844909f90a3626881b908e626b2137c0011271091652289510692259a11cc001126507d65f78a6b05d22fa207dc3590489038e07180fa83bb0ab415786f8836713440d941c589a226b20d9c5cd020506861c1848e81ef11bc21d404b9fea2a1a00fc01f009631b40d0404b974a068400f804b01ee06cc0ee81f483672fe40d080f706a62b040d681c481ef07a400f817f17ee2fe40d0800103da0d6c5fd852b000206cc7388099015a2bac5f98341065e247a025c01f1e6603dc0254181835a2b02025cbfb003e2e945fc818104722fe4000886d009615245b681ad015a2b02025cbfb000219a4796854715d6012c5f98343065e219a0c0c01f17ba060402289da847314ac7978bf6838b00047c341a1838a07a400f81c502f607145fc8bc700022e940d08f86838b007c7998bc717f62d7c0e6823882db10fc2208f3b02d102e60cd81988047071405c401f803e07a4011401f97f2000401182e71582007c0c2826e803f0b9c5608bb707162fdc5fc8023087a007c5fb8bf90a5a0a6200fca71003e11640b6847d05be0a3221ec2e7158200045fc802304df09bc5d2438b80022fe40118187174a0b9c1adcac104df06b47c3403d97822fc455c402385ce2edc560838b089611ec01181e308fd008e5fc8023174a0004436803d03622f1c0e38aeb014a09ba01ec051087a138c4384023800206b40118461070e19240f1861f10da21ac01e8a71016609ba01ec03d00ae0d6c14c444b87160b9c5608bb717f211ec22580f7000221b4435832117da31a40d88bc7038e2bac1ac80a517e511fe03f8386889711ec1c5800105ce2b045db8bf9174a06b423083870c92187c0f1886f08fe112c242c03d1d9911fe00082df1f0a1e7a23dc00105ce2b040f381ef00fe0142225c29114e1111e0ac815708823a3a118c4e7046110f62f6857520050da6000886c8647000449842e785ce0d4c5db8bfb01320c8a173c09906d22eda0b3c3531df105960b28beb05d629a20b2c2e505ce29b2001c16702ca10fc001815a884b05940b3800d14350f9e69d83b31eb90f8e1b284c0877300340028062875711fc2dd439987560fec30143979252244c077893087070e8c2d943779456288c1bf89d086d3204c57543558362135c4d6435389ae0cd21a7c1d315d6) (ReplayFast.packedGroup 6 0x313c000877b05a21e2403a878b0782024c0a3816b095a0d6400080230c361c620b5c4091b91051e3c480750f160aac2268445097a1cdc3b841398332035e141889e81a7024c1b181dd010632a43bd87710e3222a4067844280eb04e465d80d701a612b403a80010f120d64011871905563c341de877a827301d40658075014a161a095c7990f26008c459871881af034c04980d703ba020c0488001025612b206bc0d3095a01d4049836101ae020c04880010257073c38c40d7895a024c15782ad068a140400087890ee21e4c0f0842081a701d41ec85710b3605aa03ac09305a223641b3830b010601d43088a171ffa00043cc87190f261dec20980f51152170404fc3170c7101d600082d107be000410e807500020b4418581ef19c61c6203ac0010f5607bc3b8405b88a2005c0cc80518386051c00a403b86da311a00ac00100a2027c00a812d0fc5005602d812b0076034c00a875500ea027c09c84df01ad04e6155847502f1034e000866b013e016c095807511a2000402887e30271027e095807500760004028823d013e3884069412b8002014401d803f1c42035c65d81f6802b00ec0008051197604ac00a80d380b60004028803f096e224c0699013000219aa00ac001025619ac095800100a200fc02d88d1002a04e602d800100a21ffc2cb827f1cb619040f7870d1bf6232a095c05b00763c3409c820711a2035c02d812b00b6035c000805104fa05dc1c381eb022a13ec1418b60840f00ec78680d703ef008c0fb413980763c340008051027204b406b81f79d2222e4403413980020144096803b1e1a035c02d84de82570c543ff409f81ae016c016889280b700040288fdf00b501d60008051197600ea02dc001096e19ac02d8eb10995016e000866b09960b7c01d805108760b1402d860f1c824024120862d0a4100ee095803b0002014403a8fdf0002035c33585890ac22e1203ac075013e04ac01d80d7119a213c449412b800201446278075007617641968893119a027c09c88d0813f01d401d800100a2081c11d809f09b6233204fc20701ae0004028803b00ea08ec20185951b8a12fc3ff82b70002014414382671dae027c45380cd025607dc37281f30cbe0842201c89308061fd211dc0d7005a224c26a8894840f01d401d800100a2176419688cd11261ffc6e284b7056e102c1034075807600040288023007e08ec25587f500ea102c2e68d81194d12ae6b0823a807712ac01d88cd0477008c74888028077134c01d4015802a0004028823b16a10ade0008e9e807712ac01d800100a21ffc07a85950cc639a201dc00100a2008c01f86b70d761af4357859509c6035c74887150e22377c3178dd70aa2031c2768807050a00ec0f583870b3e31ec15b87f880770004028803f0046200468b83d309c200ea276c0231d221c3c389832889c700040288a13007d137e3ff831511a1135625f832d0ab2377c00084bf06fa19ac265832d0dca313411144ab8956135226dc40310051356000866b09960b7c000805103d207bc3ae44d38002135402841d9847e076225fc4b70957296409984aa896f0494255c00100a1126e32b849b175a06945c8449b833a06ac5ea449780461dfa249c0010f0d11ee000876088c7000439d41978286065a230ca53154605d4569445f967622da025cff51502012a22ccb2f170206b454a444b8502331a221c6770c71103e0bb887e862f31346558fd9062e189a1fac0f51c4a3962179c35709420bca05ec7f107de02f21f4c36114090f9e2ce8b08872f12844ab4391949628e41bf89d6818b09f428280c4859f13b46198d3b19f902f61b588911c91025e1e7849a80130dd41ea840b0ae63c3468a85c911ba17bc2f68edb001200d461983f50e7202f404b42a5867e0d0416c8c8c85130f0425f422d85023afa115c44303f1078659b838c82ef1b1c13e86671c6500b6133802c82730a044d2403b86b200ea07ccedd18fe3b6a077c56f0dbd00ee34580c707220ac422f803a81d7125c17840d584da33fa065c44d08a2147c4e040c589b6292205fcf731f0a244a058c1451b71025e2ce8d4080eb336c06b4023846e008a01fc6870249008e1e482f10d7a34fc58a802300ea0f2417886bd1a7e00fc04b80010ec61d7c058832911cd02c6058862e812f19540118075083e000437e407583de0f2404b802305e21af469f803f1f2e01d2058c001018e033c07c407580022c54472403f80022c544754023807e01d47c48023016215b414480ff0b9a3d2420e871b133e02fc0bb85a10a36348a03ac023007e01d47b880c481631a1c0464075807e0bc435e8d3f00ea284c6c8808c80eb00fc17886b919f2216c167841f000201d406a8597149209f436389290bfe21b406780ed0d1a0e5a01fc23701960b3c07582f10d7a34fc35786b910b60f240118001007e25042ca8ca71bae3b842a880c7016207cc38081e110e5032e20f82cf01d60bc435e8d3f0d5e1aec34580011b2200fc3ca8941128624f46538dd71dc232447b484930aae154c065804f003e042c1ac867a81d7008c0f383c9059e000407780eb0f2e373c3c740eb85e21ae467c8001027203ac4a141398af60c2c17886bf0db21ae41e480011b9e24f409c8091071a14045ed8919027a21cc520847b07cd04e6000893d081e148c492817d148e30945fd83071d3a)) (q (ReplayFast.packedGroup 6 0x83400e40d783c6035c23b8f3f03222a0c2c08575187a044c54a829f04a5044e089819117ba078c00a81a31779065e5388a670346294a0c8c1e301ae11dc0ad80050322102432c89d88323078c06b8a830b0215d461e8477144e000c0ad80051e7e19640f18015115a0a7c54a81af1701035e0f18c690bda11cc0ad80330726070400a85cd024a064406b829f1e2506460f185ed08e60712089c1e3116a044c77b85ec8227078c10a81e3116a00142f686590426078c45a89c681af191c08981a3167e2bd41bf8b468193173406b40bd89ae02f203dc0f5079e164c209827f00f6372c73686651d7a0f842e285c30dc6032435485a90b5a116c0c8400b8016065a0f0c00b059d076600581d883bb002c6dd4049801601220e1c00b042d0666005847c80b3002c02c4181801615fa0bcc00b1895054600585ce829b002c2fa4147801632020a2c00b1cbd04e60058dbe8263002c684412b801632ba082c00b10a9036600585d6817b002c22b401d80160072029cfdf026604940f481ef00a60fac05e80cf025603644a3896d10f2015408284c512d20a3c251896b14da02cc2c741058266078c00a84e9015a02cc03f8a4c81b304ac0f780bd07d607a409981e3002a03644aa888700aa04142748ce10166265427d84e714dd036628680d88257036405e805303de04cc0f1801504d204ac6708f348257078c00a82691fbe04940f78053017a033c1f581e9020a251c4b6896b12d221e425184090b2634d42a886c0820b3f7c09281ef017a036406783eb03d214344aa88871326128c08240d9817a0fac0f780530a463f7c092813303c6005406c8269026207a40f781e3002a09a409981390b1e02b40954139898a221409c8b78826333844a9827112d503660f780530a4604cc5ad40bd87d607bc029852303d23f7c09980bd19c2163c05680b301b2078c00a812b80fe2a4206cca5d1e9e36b45b582e90a0a141c4a440bd83de078c27d81ef00a6148c09981e3002a02f41348f90817b25bc2728b7c80a707bc0f48fdf02660d9427480bd02660d942c784e903fe07bc0f48fdf024a078c00a84c509f604ac02980d9132a2554134829281b304c40a8895b019e01fc06c413191160bcc4ac412b83c607bc09983650b1e3f7c27d84e903d213140ff8125002a05140a68131025604e40a389568257078c00a8fdf024a04cc1b284e90b1e07bc0ff84fb02560512098c88904d204c20a6c14d02a228c443b4151893a051a0a6c49f028e164c6c289f9105505160a6807f028905364c8884304d205420a2c0cf192e05120a3c35709ca304a0a2c8c7108904e609c89910946254a09cc49f072d04c63bc887481b309a406c412b84d21aca00dc1fb00350456632805080f304540f1800100f104861c1812481ef2b4c5d5819f17a501be76b806f024230c2069c7b104c502560f180950029032e065819d0409032e5d281a31545024e0498ba5154606bc5d64093812606045fc40938356024a04acb5f165e06745a4409383522b5203ac9fb13fa101200bc01708f604fc0a281fc802f3b8c0a1813f0536005a032c0650126203c03a88fd02622964306807511fa024c407813103c6005448280dd0e1609a457b409380ca03d40f1801500ea23f47ef83eb11ee1c2c47683c3056601fc3644089887e3bb203ac0231d22203a032c00111c9005e0f1801517362f740ce8bbc8023002c2f680f708120f64241400b8022002c06580650556005c0638ed50725016e3578f68802f18bc008c06500160044627809505561f6400b872700b6160446e83930776031c67a405b80160044627809503c600543b5801b84ca00e200bc0650e36002a008c0650016102c0088001119e1c62008c00b019601944cd800e8017000400888d90106022428082ad01260abc33e830b0016032c3c987990e32356c1408d428023002c065807508a2113422284f5002212f400087710f26307c3c4401180ca01d41f480928017002c0f1801508a2111427e8f0900223e843e8401180ca0aac46a805a8017032c1e3800b0036005c00880d30046357c39840d383c63c240f1801504d2114422284fd0461032e03a80d301961f32069c1471fbe0192065c07500463a4439740959336019600080cb012a1e4c0f1801501a6024c0058451088a0d9409981dd1382019445384fd1df50256069809500ea02342ac878b03c6005409984c0812b02540698075027228240954139888a032c22884f508aa01d42c281e30eb2308a095c0750f161dec3b887f30f11025604a809301a60d8c22a8075088a032c2c282ab08a2304460e831b184613f40f18fbe812b024c06983631382077415584451eca36cc04a85390d31034e065807501260abc069813900021e4c3c5877b0ab20e3c3b88179029a04aa0bcc0cb01a600043c980750f161dec2ac8455088a161422884f51a7a1e220b5c2e30719051e03a80010f1504e625680d383c60054065803f0fa209a403a87cd04121154222858517f9032e03a80d30002032c3e6803f0f15032e00080d30272051c06584ad0e321e6435b80f50d72318c2db8f8f0f12020c46c40cb81a6051c0f18015007e07bc06587c900ea024c228844d088a0d8427c8f09097a2784272807f15a1034e0a38571081204e468d800101a504e60b581e3002e11442e6813882d7008c46984ac828f) (ReplayFast.packedGroup 6 0xbc1d4839f01520bfc0ae846d09760dd41bc858b06ea0e4404640a987520e7c07080a905f1032e2f88e34812b078c03f81ef072a0a7c0f180cb03ea082c04a8aaf15ae072c56240cb83c611cc10580950195082e0f1807f07d2082c20481e3082e02544df81b2841713441ca81e3022203e4239846f07d60a8410543eb87d213440f180f908de11c45058f0b04d50fa62688395012a078c1f5847308ce11c41f48c4f03de0a8478d80af016a05645ee8ab3054a0bf40d480fb174d0fae0f181ef0c890fa60f181ef02210f86002826a872b078c04a807f1529025604a81e9038102560dd80ab012908be0df8340841708bc105811c83730e545ab406f83fa01740dc806e87bf3bec0f143dd96822d540ce8b26878f2ca454781a916ad0f065a78b4b035e2a121cbcacd03462f32019c4730066056a1cac46516862a3c0ce81c116510cde19b8aab035e2f4219bc1a503462b42194c43508660e947ca43238c12181c1d28430845728944db81a913fd056608884cf162611bc322405580aa0ca20abc1a515a9032e0658aae800f055c0ac800704550a2652b819d14a904760f780010646202408e836f1bd637dc470411d800207bc1918809051223ac471811d1ac2239a08ec001032a3f8c46f826d02390c8e0f78001051223ac011833711c50a260f78001072a238c19188e9072e202446b81ff2022238446f88e70a1a0a221cbc00103de0c8c47485c1072a238c1b78413050203d404f8c3911c2164c2038cc311cd027e07a809f1cb10c8e00081ef072a238c1b7834b113201fc4048deb05020c8c4704395800207bc00b8023101222cc474839511c21ab477388e6872b00040f780231db220221c9cb5f170206ac597432b87ba10a4195411d810e0b4408e438f98c61ae47da43879c7232f41f385190255016631480e300b106862ce81a0817b050c05e4207880e0982058c0b1040d03a6074811c87070fc44e243679232245c48a8cc7121d0d0e000890c805b00b423f432d80022452016c001005a23aa194ca7114f2178453b4323819e0fd2188c3a308690c2e40f82610b562022181c34306820e8c74442e3804624ca05ec48101790b765aa8a8d03522c9a168cc630d7218f431f8f23072a379a167c00110d50ade27581dc855f021c7414179872a38b436a404d82f2013400e42ad8a6e2cdc21141278002008c49a410d875a040a004c009021a078c01f8023024e09a415687290e56211c4228e210652210a156c009021a2ec4004810d03c6049c134803f132a0bc42058e210d7a264c357889d07a6255471e81e9110d049e004810d1d22002408682f10046211c2cb812704fa12ca093c00900fe078a004c001024e0ab440e8bb100110ab601180088337066c45a411583360452155c19b1be500560cd8eee8017002c00a41e383c6005214cc19b05310a560cd87ea8527066c22341b3833606ca147c19b144d0a1e0cd84248507066c188427f83363d82138c19b05b909ae0cd865884c7066c4d640678336019a120c19b117d004e0cd8012847b066c553423b8336272a118c19b135d08a60cd87a4843b066c46a41038336040a06fc19b01bd085e0cd8da6842b066c801421183363182106c19b1e7908260cd8de2840f066c1144205833635220fec19b1ce1057e0cd815e83ef066c22941f1833609aa0f5c19b1e71079e0cd88a683c3066c63241df833628ca0ebc19b1ded07160cd8c5c837f066c24641bd833631a20dcc19b09b106de0df8014836306dc00a4191837a00520b7c1b90029058e0d8801482b3066c0ac415b8336056a0abc19b02ad05060cd81f0825b079c00a4111833613ea07cc19b09f902060cd808081db066c27b407b83be005201cc40707a234542b98f0d0b9200e468585ed006a172c39c81e10da500e623a857d1415006e0008928801301ec000810d019224f407680650072033400d8267002a24ec2048a17066600244ec834706ca244c49484dd117a247a076c0ed1c9e24ea076c315103a07fc48f812f0b8205dc1818c0306d2244c38286cd06d601846268929052a1bca03dc111021a03240768001127a1024097881d04de164c2e680f90f0a07ec03d40f984de0f3c0328d6d019a3e7c6bb802504da15441e880f881db0434064826f01e210243f88001103a24f448981ff0b26247c076827d0d2a17fa088c10d01920cbc1378111024f000449e41118b26044475a80f1024e156409681ff0002244c0a0891e825b319c413412794b20092088c3cf0b2604bc0888025080e37ac19983650002207448987ed123d044600080cf08962072086c05301930c8c0f180150192261c134810d02c620ea086c3230192261c086898903d2103a086c32303c635d2064c32303c6005403f80c9107603d40c889891cb618e4655810d018e044413287c71fb201ec4b88d15130903260648283064503260b78323019204b404c8ed6819305bc19181e3002a01fc0e28ab5019203fc0eb8a9b03562b0c78d812705422ac20ebc0d703062ac20e2c19104fa26220b7c191131220ec140816f018e0c8c0f1801500fe20ec07a819118de26220b7c16f0646078c00a807f038a29fc54482a10992033c4b841c5907605bc19181e3002a01fc0e283f5018e033c4b885810726075c7d541c59cc20646627832282df0c8c0f1801500ca09940b780388227)))) (q (q (ReplayFast.packedGroup 6 0x33420481070fd203d405f886d1a360dbc6e088651bd60eec43480cf05661b2403f834a817f000c00080cd0812118c29480bf10de285c01c833306ca21a4432849510cd02fe00180bf0002041c75187e8820f000c00080cd081202fc42b889903fe3c64437836910ce21942c989ee819b000c0008871017e0534066816709d2000c000886910e2041c437416780060004066886910e202fc2e085f7082604bc3f48489013d0336001800110e2053420380cd09fd053600180bf00020dac1b2836f10ca219c1018368819b000c05f800110e2170409787e901ea330c6e9886e817f000c066800110e6060c1b4800b10de02fc2628085000621941ab800b10de21a43f982b310e239f47a78551180a0bb41b28866819b000c231800110e603340a6818310ca3dfc433834900160dbc6f58167025903360018001030621944398f7f10ce0d24005886106de092c6f580cd01ba2c420c1c0030002060c438819b88120cca0c1c18300060004439840707ae002c437889d0c7633ec78c87e88307000c0008873001621bc6458868824f000c093416380060c820a0c003028104860018f36821702ac1c940ed816a012a065c0ed0962032a082c10b1341037e20d83990c0631d4082409581ea22a431c8cab189a3f6418e810b0465014e0018155124e283c26e80cf05e60cac167807f00f500fe08a807a8007078c0018285012a07bc14f8f2b0011000e01f81e303d206f40298163000635cc0c182a301be066c7d781208307078c0b180950542001a0b1c03f08d2078c04a81f881af26740d489ce807f078c04a83930156024a00ac0f50325001e0b18bdc8007000c109809503c6055c12682a303d202d411340038006035c00381e2800700fc0f181df0006060c0f1801505260e0a06bc1e303be060c001403f83c6077c001803f0306035a01fc1e303be000c01f826504d224020abc15713a50c965e781a3159d0c8e171849d0643008c48842ff826a012a162c0ab11750aae0558b9e8307078c0c1809502c50a6e5e981a315a5098e0fe8e4884b70e9c6398479034a0cea0cecba717e606745e741bf893606fc049425383da029c2ae81bd05f908ae1348126835708ac0d581af1345089e0de869882a317b420640b180a2081409f846d0162129c0a882270426090e06c825301fe0a2a058c0b100a1055e0ab8bd5035e2aba113c187037a0e2c34c41578346055a112c0b50891086601180c8841702d434c41b7816206da0d2c3a51c9503b623780cb89a203b2029c0cb00a504ce0d48132807b00f41cb81af034a2aa2094c1290bd9069e53181a7149d07e6055844883af0d6424741cb800224aa032c11d00c906c61138b0b00c9066629785fe831b00a43d7418984ca04720b8cba703522b3a0b3c86910ca21c40b8818882c72f940d78ab2829f008c435413397562e240b98a60824b0ba4367861f0909032e09980ad0196078c150829b0646025409284d71df50496065812503c607a409982a105360c8c0f783650112098c04a80cb05420f7a099c0cb05420a6c1944125812a032c14d82a1064604940288cb9074a168421a854106ca3142092c125019501a60348080824b02540f182a102ce22ea065c1331dc902f60d18b4880170f64065800b08d61332005c247024a032c2cd83d9029e37ac274842d026602bc05080ab07de0fc41f98e3702c6226c19280890b1a002c2dd80bd00a2153412d400b8b62088411f8eb900a2050416a800a82c7053c27480ab0b3637ac1ec83810d31053e065859b07b202b405a836b06ca31541f88e37064a02240a785bb07ce02f42ad8050829f04940658365016a31541f88e37064a2964044858d1f960dac14d823f04da0004065814f003621b43128912829f032c0b18b0d0879049606583d90b46131c0c6812507e238dc37b814f086a3ad41f1414f824a0fc471b8c9b0b461bdc20383d9019639f4266859b016a02ac0a784af0332014423c869882c73afc3d1891a82bb18fc19c414f8c1e1a62092c3d90e3a3152070c0010f1d032e65d844f15420f640f682430a7e38ea058c187028102a650f80a9030606441558213005e056c22083fd07f60cd412d40a9830602c4070837506f6032c75980a881970fec1f68477019502a60c180b101c20de41bd81f9015103860eb81b68163060c1fe83fb043e084c11080a9051a096a054c3fd06ea02a416283fb024a053a054c4370152038410f82190162057450c86ff142a06c419089a882bb02a4070821907fa0fec12d80a90162038410f816f1439053e0b1825a816302a40708219044a087c1d4839f01620bfc166814f02ba06bc39940b188da02c20aec0a901c2087c50e414f815203840ae821f13510386054814f01c208840e584691351072e1fd83fd01523c84070c0e102bb0ea41cf855d014e0bfa070c0a9041602541fe83fb01c2072c1bb815d02de096c109814f13510dde1f683fb0bdd082e1fd837507da17cc09281e3000203841bb820b125a072e0a781ca86ef1d044db420b84160c8451b85e11445082e4d585e1137904961fd83ed0be60dd4070820b024a0572105c3770e6a06bc0e5c99d06fe26c20aec375000201fc4968269135503864ea8743137902a605483a9073e038417f82fb040a06dc05a815c81c30ea41cf80e101660be20aec9a113d20c844f140a98dd6) (q (ReplayFast.packedGroup 6 0x43c02882c5025901060f6808100920fbc0ff8041011e01c4045840708f210240878f7f06c604b4031842701420d0419f853f076600f40f08355000a11dc1d5808d00aa08e411681f880c704b4020808f00e2022c040840708f2043c1b18109016e14fc14e803c808302041f7836300820cfc16d806280830104031c029011e0614031408f8102101c23c83ef06c60f5c70c8f65013610d2045c469010207fc1f983f11efe041a040c12d011e022c040808f0232043c1b181ed013a02840de8cdf085e01c41d1803d0a22071201ec165007a0cdc17282eb034e29ca001c0030455090e00182428493000c17f423f80060c8a058c0030161075e00181d6836f000c0db40e18006038211cc00308fd08ce001830a805b000c01642278006123a00dc0030035085600184928407000c24c420180060cba0fdc003069d003e001800e83f3000c173417d800605f20f7c00304dd039600180e48293000c0a44161800605820f4c00310d5078e001871683bf000c3bf4135800604d20eec003123d076e00189248397000c40b41bf800624720c9c003125d064600189268307000c49a4179800624b20b6c00311c505ae001879682cf000c4a14163800620720aec0031041053e0018248828f000c145411f800623aa08dc003126d023e096811f06c63dfc08d87e718e601c405481191986043c20b81ff03da023c002802902ca006402484a3066e07840fe8340811f000c09f815b0882040c7088401011d047e1b1811b0152105c01780670321046e1ff811a823304643f3846d06c6330c28a81ed0985046e65f833e82330d8c08c4081805e020208cc0a10865043e1b1853d06060284084c43508660e8c35141078006384205ec0bd152903c61da848a802f000c68d8529025a005c0328107027e050c078823d05fd005e1b684b507b607ec00b86ad021213ac27781dd05aa1cb4180410983f604b41b684b503da152410a81be820f12d41ed8575141e2e4c68182b681e3000c24b40e98a0e05ac0bc838c80bf000c0118936807f0fbc1ff85f08033000400c4037806e310a00cc003007e041c02f8019103e0b8c1b5836f00e208dc1378941137238fc04ac63f0e12292200cc003007e041c043805f068e0254283826f06de0db40788071078a080400c4095807e041c04380f500be0d1c04a80f106d6042204ac0f51aca046202fc003007e041c04a89411372017c17180bf103d017e001803f012a26e402f8107081203a440f812f11323c641378523055201c2074c003007e02544dc8941020e02fe07a808704aa1f6c0c983e50c7a0e6c0ae40958006017c01f81070b8e02542048e0308660ccc1d2812f00e202fc40f82cb04de03d41a88e5c80bf000c1ad809501d2207c09784ff03963ad402f40e980060d6c04a803f020e021c13d87a3028e03a413781cb1ff201c204ac003007e041c07882e30d0a207a02fc003007e041c038816d04de02fc8078940807f000c04a836500be00fc08f881f01ea10545f98cfb0c72313418b85910b7e17742a88d0b127d0256001803f01e2017c08f83bd103d017e001811f103e017c038810f04de025407880cd84f6033204ac00300be01c41b08deb039501160018061008a0124124869c80bf000c0e58003079a00fc08f881f0236186c078403f800600fc038805f012a3dfc1ab826e812b000c08f881f12820a0402f803f00e20d1c0018deb0396033c2218e5880bf00fc03880f1078a000c08f8d5f103d00fe001811f103e043c137803f06b203c201bc03701360b1a01fc00307ae0d1c08f881f1bd6072c01f8dc907de226c1638083009e09dc1e18094807f000c1a38deb03960f5c08f881f021e09bc16980f500be32cc17d84910562033c1e186270d921a6c350831f18c61b644548e931cb100de1eb82d300be0bec01b8031057632cc5b383ef0812392463e8f0f007d047e00181ff05c5043e08780f100063dfc4a08d1b062a0d6a087c10f0d2e020c0e7410f80062ec44a041099ca201c2083c00300022482078c0030471034e4618b75015a2a52066c0f5071e373205fcffd001601c42d7808c8147000c078407d80e212741e58595185901c60008003019a034c48b8107102a04bc0ff80bf00fa243c1ba840711ae244c0878071123101f600180cd020e20540ff80bf060e04bc069891706e60df4067811f1232170413e83671bfa244c270834d00fa028c34486f5064e0424688411f8006033c06680d3122e002c42f832c820f000c0698917020e244c08f8147121d047e7fe80cc820f000c0698917019a041c487840707a2047c48c800b065a053613d842b1cb1041e00180d3028e245a04fc0cf082a39643658107013d051e06783c3082a33ec13d86390d96027c62685dd0709041e31c85dd10b9034e00180cd01a6243c52c8deb025e0dbc1b281db12261e8c05f40d3800603342e68d0b0aa2164434d8c63020e2454005885701a639640ed410799de0332008c575047e0042066c00302c6076c74880cc811f023c0a340cd8006000448840bf80060d0a024c0010006033405f814f0fd203d416784631a5609ec67f8c6310d21ae468c86b7078a21bc43280491f6a0da2066c003019a21cc05f814f0fd203d4167846309120c544cc8cff10e221a4356835906d1033600180bf029e1fa416788731dce21ba05fc0030002) (ReplayFast.packedGroup 6 0x29401880a9025a07b40de803b00e200ac01980b1007900ce20e81fd049e01ba015cc7120220542003c029000e04b2014c12d001a027405281ed037a04fc2a18f1b08e60bf4038802900563a1c7408299043603fc06c402b80560122014c21300520032015c019094606e2014c1d103da150c11b84731e3614f409f8047029e0684121400d801a151416680b6801b04fc09681ed0066088401a80b3051e00a4220800d011a00ac30c403583da02dc2a38b1b076e053a019c3c102590036006812c806304b40f68030801b003405c8156806309fc10f8033000d00ae1da83a7037a07ac17c4005816e0274053841d0a8a150c09681ed16360e9c1d683b5173e13440fe826b000a01cc02e83b904a2101417c8f5b155a03e2010c021005600c42ae8034806300ac018835300d214fc04580ab0181022e23381f480d300ac0108034806300ac0108031006b02b40474031805600c4034810a806300d401580ad015600c40dd817f0132008404580c915ce074c5da40c997f202ac056831b16a9022e045802a806b00ac01a808b81562d6a01ac02b013202ac06440318116007a015c03501b600c4570802b1716032c0e38b86819700840658331011d032e01a802b01ba0352018c0df005700ac065803081bf035401a819f00422efc18e89dd01bb02d47fa40db80563c6c06a803501423fd206ac0d514f6028454340d581b60084015808f06622a9414a81d3157d00ae010803517f20354015831b01a100ae01a802a81b702d454340d5956e06b45ce40cb806a024c034c021019500d60108069006a032e2a28543011d00d601a8069019606dc010808f08e6029457189bb04e22b940e48ae8819701a423980350042032c06a808f016a09c459981d3038e2f1206ac1b700d1032e39f80698196007c0108069011e03541b5807081ab01a4010825e81970084034808f0a822fe401a8a7101ba032c5f68bf715822edc5fd8125054d01a60ab803508da061c1aa8bb717f6074c1778aea806b31b401a8069016a0302034c02103e2023a01ac17b004205040f88545011d00c600f81111e9a34da010c021006a07b40de80d5006201a424d40d5806a07b40de8021012500d60108bf909ca006a015c0b508b1008607984710042191407880d50056036c00d80df006a0ae468a8071036a006424e80f681bf008407880e301be1ce2076c0ed13b9013607e8c85009903ce0788471004207dc1148139050503c6010811081df00040be40d588e200844dd402b88e20afc079802181b615142a1802b0042035423c8b9e804315142a1802117ee28bc5f98a7105d601c40d283d303da03c418040db852e03bc07985450a86036a079c11101c6037a077c48706ea0a5c0188471075e0b5c16a82f705ea03bc08881f701c604e403340ef804207b40b440eb86b20d34073c001037d03960f3826281c7102400f40df8666007a010c02100e22fdc53882eb17e503765fb8a7102e62eda010c2df011e14a409681ed037a2fdc5d28a7100422eda06ac3e107ed032e16f8c7304bd008622e80210761032656e81cd1679023e17e816500e100de199836b07ae010401b408d81c6044a045c4e91d6a1312032c01b00e2029c04e80b3015e01ec0c5818f078e092422c82dd093a07f407d8019067e0a942cd83a3070e032a031c2e900e1015600081ca8037015403280c90432023400d8d6103dd006e00485c710a6376c031801a80cb002402a8409066601c473e855100ca1a6c1df8085003501960048055081208dc046827b001607bc2ca82471cfa11bc2e3821518c6216c6e68ee9046a03cc04581f301be0d9428c851b139207d46f5818102de356406e81b080ab015404680bb0011018e004800b019203d406a40558402002407a805500ca213c00c800b01d6032202ac0e500360154031808f03de03bc007408f81ea105408b82010012002c2bd80e7019204d45fc82f113be2d742ed808e80c703d4100800904da396431c8c6319561ae47ab81070032002c03183c90191041e6ec808780f6012202ac0e5003601540f7808704da396431d8c630d721adc12c80c8810f0024043854e81df101c1e8814c810f002410a820104ce0194072801b01de041c2c181450116021c77482d1010a0322083c0e5003601540f78107079e03d408b827b18762d8c0638cc90269041e1e78551001e33240638d4480ab0024072801b0402099c03285d301ea105408b8215001615ec1ea80c9026a0bc465b81cf0d721aec35e826d010634fc30580e7020e17742f089e70fba19fc0458305113601540388d670091041e4f68b7f08720c4c18c8b73015a2a4a073c3d50af6166c2e886d108e2119c6b980e718e1039607a8415040200241e18c8b0032002c03180c90d761e7409b85dd062d023e35c86bb0cfe32ac7be408d8002058a045c00103b9018e68c80c880ab166c28c851b02620762028c00103b501060968363021e010402a805103fa08c4057831080a3029c02840558116018c7b680550082043c1b183530a7e04b4038811513e2034400282eb05ca0b045348a5f0352293a045c06305a60f5c3dd40818566394a031c36300c60fbc1a080a100c60fbc1af8071081207fc0008f7f0fbe006405180e50406081c111869f0df62284096406386c6015403181fd0259018e19e83410746028421740558082))) (q (q (ReplayFast.packedGroup 6 0x2c540b680130012027c520819080270004029400d844e00047da86bb03ae001c00680090292079404383c9027a29d403580e900e2006402782ad00aa0f6c715400d801a012453a862f0032033c0aa8260801b001403d4007800e089c7cb8202800f000465680cd023500160028013000e00347568013000e0892009c0170042057c1028013004e0632009c017004200a40fb822908e604e410482cd00020814054801d0c8a001c009800d00e200ec1b880b5082e0874235801b18ea006424e80ff014608ca010c0170042054c0a04021802e11cc054802903ee08a409c801d059a00840158283002e11cc0ad8187059a0dac17e402b82b611ac00c8187000e003403882c30076006c05a849d0e99008600b847302b6061c01480a903ee08a409c801d059a001c009800d004201c41b882c30075008600b84730c8a02a4014814b18ea040400b847302b605ec32280a9005231d40fb8229027200741668021000e0134017806d005604d405b402f83ee005c166847302b6061c642802705fa096c09d4027802e00a405481f7045211cc09c801d059a0084003802a803b00bc184814b00cd005e003800d173e02b40ce4007800e00a42e681bb0be1001e01b873f0052173401b801d004207f4135807309a2006c00b8013001a001c05a80270206267c785810501ad009e20d80ef134d001e13580730b9a07f40148075000e06a44da81b2803b07f413580730742134478d8141028602cc057818500c210bc032841d021a016200bc00d00520d4c26b84a50b9a040c054801701a206ac0598020802f004c04489ba802700a420c80130b9a005c00e80b30042009c26b8103015206ac7a685ee804f007405280130b9a07f420c8029068a0ea40d985f0803b004c00b85cd02820034014801d0142027478d80e5004203446398187004e06bc5b7401d83fa1064152833f068214641d48102802f07f404c80ad045d004e00b80ad0476026420c8029002608f401e80a9005e00741078067061e172c2e382d90a3d00f600b80ad015600341ee40178282003400b818701d9005e5cf803d01660d8403880b518e6005a01ec141001a27740c28325004100ee010803b004e068c532403b97de2b2c0d18bca801b0034038800506ae006a01bc02913b100360148333000a006c01480eb001a028444d8159007d003600280370282006c075889b08020ffc1fc82d308320d1c030868d016e0064106800d02460bea01bc005003603ac0488141001a1a3400c402987de10240148347000a006c07580311136194416980a1013a00340a08fcd003100d644d803186ae01c2014c029016a034c01480b3004206bc5c080290166034c010802900ee00c405a8bc2806311cc0698021005201dc2a289bb005702d405e402981a601dc0148bf302e20c942398c6d1e3608443a8402981a601dc0688029030a00140a0402981a600840d78c18804f2b1c5288acb05fa018a004c001006200140158009040207ec291834d0472140c014836b16e202fc09781f8801300a415a802906ba001400483d90056038436b8035191e30fc1f783f907fe100418681c30a3e18cc2548c87008620140138245003a051c0618256806b00ac002802906ba00d44028cdf013613fa01ac083000a00a41008009005608e425d80c5009100a601a81fb03fe07e401b8e590c821c340028201005600a201bc03503f607fc0fc802b050208e201ac071000a08040158239002b025442c4009800200ac11c80190b2600d40c18037001201040fd803b002a07e201dc02b047209f40158239000200d40c180370012235c0bc804103f600642c980cf1ff601c409085ff0e0a1c1c6268ce90c4e0ac425c86c7009100de0158529000200d40c180190472141475181f9025e07fc7c94035805608e400c802303f21adc35c85b7000a0022015c02b000200c609381f91d22060a015c085005601c400085af02f100ae019836b07ae002c00c8001006a04bc0ff86cd03f605e4208834d0a0e16541e78373008a00ac01882b10592189c75c8c4d09221b946eb4035801607e401980851d6a00dc3d181fa8067001400d4031882209741ce402b85fa0bec24882c90d0100a65248238802f1ea452e400d8036028c0eb4007936606a403a4005800204b4002801700fe001c0a3820304fa00a2003c005002e04b40038265023a0034509826103c63434094401784f6005a014cb6501562b1200bc1ed01ea01246e6863b1a7e33a400b81d50031005e00681ed0092005c6b38070801b07b40248005025a0034003802904d203d46958dd904f618f400c86531542065428082af03f500a613481f8801b04b40038005000207b4024812d04d2059c54c815c800f0a440104005801a04b40f681bd000e0014055820a801b001c00280ab012604b2003c1ed000a012405580af025a150c003828d050e00840998460800f150c0968005015e00840f680ab016a001c0de82fd00e20a6c19282eb032d001e09682ab000b04b40f68007001a14f42a180050052029c04c802100920a240158175037100ae56d8b2d039a2c8a014c005000e012c0964005801a1514003812d042e06ec002400d825a001c22c810b0259001e0f6812d037a001c05681c10aba11a4129845f00e1001e09681ed000e09040c48020800f07b4003814f000e0884014800d013a) (ReplayFast.packedGroup 4 0x1c40a4835700f9004e2d284070b8e14d46688d5917c5003e1398002801b18ec3838cfb1492080a003c27d04f6080a002c003153a000c0ff812f083e0004038823702fa001400c8ce107b2002400384a1009200341658351002a00b427086e70db6064c158840707110036004805114921c1466e82bd00f5001e004800102fa001c028859704fa0d5c2708198800f015c00483511bd1001600181ff00e208dc0008005093a1b8c6eb400582fa1a3c67c8a491c7e076a001c007000614a405d4003801a00642ca8007004614a4000805f1492141438387090d5e1b640018071006208fc1e587650b4e13746be807880070004003805f001a006404b80490a52018400f807b000a000a006c00700460004006805f14921c1c674800f0d8e07a2007c0070002003402f8a490e121b643828505001e00c4341807a801f1a2c011868d01ce0d341838b0f00f5003611b8007801a0334006827b01ea001c00081df0e92039c00781e902c2376400c80131c72401c28c851b02562c4c59c80a1016a00d45dd4013801a03d4000800f03d2376400c8007002600040b0827b08360f6c09a8ebf03220dd445840138a5201e4000800f03d200340388031094214dc3fb86d4801f003407a827b00021d240738007001e33ec00c863b0b361a3469f8071079a)) (q (ReplayFast.packedGroup 3 0x202003c01500310006001800b001a0014000826104060dcc1e184130b2e29243828707189a34fc67486a90c4e1b1c1648049000e01c41708278800f1c14626862705620f6425d827480030014001800b001a001c0008e590c821c345248ebf032500360028003001e01c40098019002e002c0038001079a396400686411a7e1c3458a8d671492047c024816b0022223c00480c70d9609a403d4017801614a400081e3040600e452480090e0a05dc2e08cdd009233c403d4013801e01c40028013002b005467d82031e863da200ac05b0c75004e0078071093a165400180050a52004c00a8cfb0c761abc69640158002) (ReplayFast.packedGroup 1 0x330a52000c002800d00020064012800719160022003c529004a00642ca819b00e212740038e7d0aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24869 : (runProg 6 (evenMask 217) (s24869,get4 s24869 0) p24869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h28 h38 h64 h72 h76 h78 h87 h88 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s24869 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5218,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1314,Z6336,Z1314,Z1314⟩,⟨(R u109 Z2326 109),Z7812,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3237⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z5410,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1592 23),(R Z6917 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2602 113),Z3649⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5645,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1888,(R Z7186 u16 16),Z1888,Z1888⟩,Z2787,Z3880⟩,⟨⟨Z1024,Z5861,Z1024,Z1024⟩,⟨(R Z2176 u46 46),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z2991,Z4571⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1348,(R Z6572 u94 94),Z1348,Z1348⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7850 u64 64) u128 128),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3432⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5468,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u88 Z1668 88),Z6942,(R u88 Z1668 88),(R u88 Z1668 88)⟩,Z2647,Z3712⟩,⟨⟨Z761,Z5771,Z761,Z761⟩,⟨(R u38 Z1962 38),(R (R Z7291 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z2836 u87 87),Z4232⟩,⟨⟨Z1102,(R Z6038 u16 16),Z1102,Z1102⟩,⟨(R u107 Z2227 107),(R Z7456 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107),Z4608⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1457,Z6692,Z1457,Z1457⟩,(R u113 Z2507 113),Z3467⟩,⟨⟨(R u65 Z440 65),Z5494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1779 u102 102),(R (R (R Z7008 u64 64) u94 94) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2677,Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5787,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2046,(R Z7326 u16 16),Z2046,Z2046⟩,(R u88 Z2876 88),Z4296⟩,⟨⟨Z1140,(R (R Z6100 u64 64) u128 128),Z1140,Z1140⟩,⟨(R u43 Z2245 43),(R Z7599 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3108 45),Z4686⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5342,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u14 Z1533 14),(R (R Z6792 u64 64) u128 128),(R u14 Z1533 14),(R u14 Z1533 14)⟩,(R u49 Z2529 49),Z3572⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5611,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1841,(R Z7073 u94 94),Z1841,Z1841⟩,(R u38 Z2748 38),Z3854⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5840,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u72 Z2082 72),(R Z7373 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2965,Z4430⟩,⟨⟨(R u88 Z1240 88),(R Z6264 u16 16),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2307 45),(R Z7755 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3176,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1324,Z6372,Z1324,Z1324⟩,⟨(R u109 Z2358 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z328 72),Z5415,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1614 93),(R Z6924 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2614 113),Z3671⟩,⟨⟨(R u14 Z679 14),Z5651,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7201 u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u23 Z2802 23),Z3884⟩,⟨⟨Z1031,Z5865,Z1031,Z1031⟩,⟨Z2201,(R (R Z7410 u64 64) u128 128),Z2201,Z2201⟩,Z2995,Z4576⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5282,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1355 u94 94),(R Z6592 u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2476,Z3437⟩,⟨⟨(R u72 Z392 72),Z5472,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6965,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2662,Z3719⟩,⟨⟨Z775,Z5775,Z775,Z775⟩,⟨(R (R u38 Z1968 38) u46 46),(R Z7302 u16 16),(R (R u38 Z1968 38) u46 46),(R (R u38 Z1968 38) u46 46)⟩,Z2840,Z4237⟩,⟨⟨Z1112,(R Z6062 u28 28),Z1112,Z1112⟩,⟨(R u107 Z2232 107),Z7479,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3075 u28 28) u64 64),Z4652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5310,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z6708 u64 64) u128 128),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,(R u113 Z2511 113),Z3495⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5498,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1784,(R (R Z7021 u64 64) u128 128),Z1784,Z1784⟩,(R u49 Z2682 49),Z3771⟩,⟨⟨Z894,Z5801,Z894,Z894⟩,⟨(R u38 Z2050 38),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2887 u128 128),Z4331⟩,⟨⟨(R u23 Z1161 23),Z6160,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7612,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u109 Z3137 109),Z4696⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5376,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u14 Z1539 14),(R Z6849 u94 94),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2550 113),Z3602⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z5615,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1853,(R Z7142 u94 94),Z1853,Z1853⟩,Z2756,Z3861⟩,⟨⟨(R Z985 u87 87),Z5847,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2092,(R Z7379 u16 16),Z2092,Z2092⟩,Z2976,Z4450⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z6278 u16 16),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u45 Z2311 45),(R Z7776 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3184 u46 46) u64 64),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1330 u28 28),Z6420,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7832 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩,⟨⟨(R u72 Z335 72),Z5437,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z6929 u16 16),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,Z2628,Z3682⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u46 46),Z5756,(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,⟨(R Z1939 u102 102),(R Z7251 u28 28),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2816,Z4194⟩,⟨⟨Z1042,Z5869,Z1042,Z1042⟩,⟨Z2205,(R (R Z7422 u64 64) u128 128),Z2205,Z2205⟩,Z2999,Z4583⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5298,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u28 28),Z6620,(R (R u27 (R Z1381 u11 11) 27) u28 28),(R (R u27 (R Z1381 u11 11) 27) u28 28)⟩,(R Z2484 u128 128),Z3454⟩,⟨⟨(R u72 Z397 72),Z5478,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1731,(R Z6993 u28 28),Z1731,Z1731⟩,Z2669,Z3733⟩,⟨⟨Z813,Z5779,Z813,Z813⟩,⟨Z2017,(R (R Z7310 u16 16) u28 28),Z2017,Z2017⟩,(R (R Z2862 u24 24) u64 64),Z4246⟩,⟨⟨(R u88 Z1122 88),Z6074,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u107 Z2236 107),(R Z7525 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3093,Z4672⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5317,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1507 93),Z6725,(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2516 113),Z3539⟩,⟨⟨(R u12 Z475 12),Z5502,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1807,Z7027,Z1807,Z1807⟩,(R u113 Z2714 113),Z3816⟩,⟨⟨Z920,Z5807,Z920,Z920⟩,⟨Z2055,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2055,Z2055⟩,Z2946,Z4346⟩,⟨⟨(R u23 Z1166 23),(R Z6198 u94 94),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 Z2269 107),Z7623,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109),Z4704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5380,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1578 27),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2554 113),Z3616⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z5632,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨Z1862,(R (R Z7169 u64 64) u128 128),Z1862,Z1862⟩,Z2775,Z3866⟩,⟨⟨Z993,Z5853,Z993,Z993⟩,⟨(R Z2096 u102 102),(R Z7385 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2983,Z4556⟩,⟨⟨(R u88 (R Z1249 u87 87) 88),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u109 Z2316 109),(R Z7783 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3208 u94 94) u128 128),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,(R Z6542 u28 28),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7839 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3339⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5442,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R Z6937 u94 94),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,Z2639,Z3688⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z5760,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u38 Z1953 38),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,Z2827,Z4216⟩,⟨⟨(R Z1091 u87 87),(R Z5992 u28 28),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2217 43),(R Z7451 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3028 107),Z4588⟩⟩,⟨⟨⟨Z88,Z5302,Z88,Z88⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R Z6650 u64 64) u128 128),(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,(R u49 Z2492 49),Z3462⟩,⟨⟨Z406,Z5490,Z406,Z406⟩,⟨Z1772,(R Z7003 u94 94),Z1772,Z1772⟩,Z2673,Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5783,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2022,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z2867,Z4256⟩,⟨⟨Z1128,Z6088,Z1128,Z1128⟩,⟨(R u107 Z2241 107),Z7543,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3102,Z4676⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5323,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z6773 u16 16),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u49 Z2523 49),Z3559⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5506,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u107 Z1827 107),Z7045,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2725 113),Z3829⟩,⟨⟨Z931,Z5815,Z931,Z931⟩,⟨(R u38 Z2063 38),(R (R Z7366 u16 16) u94 94),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2958,Z4356⟩,⟨⟨(R (R u23 Z1170 23) u24 24),(R Z6244 u16 16),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u107 Z2274 107),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3158,Z4708⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5399,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1582,(R (R Z6883 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2558 113),Z3620⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5640,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1884,(R Z7181 u16 16),Z1884,Z1884⟩,(R Z2783 u102 102),Z3875⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5857,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2987,Z4567⟩,⟨⟨(R Z1304 u91 91),Z6325,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z7793 u64 64) u94 94) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3232 u64 64),Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5219,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1315,Z6340,Z1315,Z1315⟩,⟨(R u109 Z2327 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z300,Z5411,Z300,Z300⟩,⟨(R u93 Z1601 93),(R Z6919 u16 16),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2603 113),Z3653⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5646,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1889,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1889,Z1889⟩,Z2795,Z3881⟩,⟨⟨(R u88 Z1026 88),Z5862,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z2177 u46 46),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z2992,Z4572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1349,(R Z6574 u94 94),Z1349,Z1349⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7851 u64 64) u128 128),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3433⟩,⟨⟨(R u72 Z388 72),Z5469,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,Z2648,Z3713⟩,⟨⟨Z772,Z5772,Z772,Z772⟩,⟨(R (R u38 Z1964 38) u46 46),(R Z7294 u16 16),(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,(R Z2837 u87 87),Z4233⟩,⟨⟨Z1103,Z6042,Z1103,Z1103⟩,⟨(R u107 Z2228 107),(R Z7457 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3047 u91 91),Z4612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5307,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1460 u76 76) u91 91),Z6694,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,(R u113 Z2508 113),Z3488⟩,⟨⟨(R u65 Z446 65),Z5495,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1780 u102 102),Z7012,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2678,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5788,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2047,(R Z7327 u16 16),Z2047,Z2047⟩,(R u88 Z2879 88),Z4304⟩,⟨⟨(R Z1146 u94 94),Z6112,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7601 u94 94),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u45 Z3117 45),Z4688⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5347,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u14 Z1535 14),Z6811,(R u14 Z1535 14),(R u14 Z1535 14)⟩,(R u49 Z2530 49),Z3575⟩,⟨⟨(R u107 Z551 107),Z5612,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1847,(R Z7086 u94 94),Z1847,Z1847⟩,Z2749,Z3858⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5841,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z2083,(R Z7375 u16 16),Z2083,Z2083⟩,Z2971,Z4431⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z6266 u16 16),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u45 Z2308 45),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3179 u46 46) u64 64),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5241,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1325,Z6392,Z1325,Z1325⟩,⟨(R u109 Z2361 109),Z7827,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R u72 Z330 72),Z5416,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6925 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u113 Z2616 113),Z3672⟩,⟨⟨(R u14 Z688 14),Z5652,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z7238 u28 28),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R u23 Z2805 23),Z3885⟩,⟨⟨(R u88 Z1032 88),Z5866,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2202,(R Z7414 u94 94),Z2202,Z2202⟩,Z2996,Z4580⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5283,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1356 u94 94),(R Z6594 u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2479,Z3439⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5474,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6966,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2663,Z3721⟩,⟨⟨Z776,Z5776,Z776,Z776⟩,⟨(R (R u38 Z1969 38) u46 46),(R Z7303 u16 16),(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,Z2841,Z4239⟩,⟨⟨Z1113,(R Z6066 u94 94),Z1113,Z1113⟩,⟨(R u107 Z2233 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3076 u28 28),Z4656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5311,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1465 u76 76),(R (R Z6710 u64 64) u128 128),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u113 Z2512 113),Z3496⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5499,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u43 Z1789 43),Z7022,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2708 113),Z3773⟩,⟨⟨Z904,Z5803,Z904,Z904⟩,⟨(R u38 Z2051 38),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R u49 Z2902 49),Z4332⟩,⟨⟨(R u23 Z1163 23),(R (R Z6168 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2250 43),Z7618,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3139 109),Z4698⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5377,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1541 u29 29),(R Z6850 u94 94),(R Z1541 u29 29),(R Z1541 u29 29)⟩,(R u113 Z2551 113),Z3613⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z5616,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1856,(R (R (R Z7144 u64 64) u94 94) u128 128),Z1856,Z1856⟩,Z2762,Z3862⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5848,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u72 Z2093 72),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2978,Z4452⟩,⟨⟨(R u88 Z1245 88),(R Z6281 u16 16),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7777 u94 94),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R Z3205 u128 128),Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5245,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1335,Z6440,Z1335,Z1335⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7833,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨(R Z352 u87 87),Z5438,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6930 u16 16),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2633,Z3683⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z5757,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨(R u38 Z1946 38),(R Z7255 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z2818,Z4195⟩,⟨⟨(R Z1067 u29 29),Z5870,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2206,(R Z7434 u28 28),Z2206,Z2206⟩,(R u43 Z3005 43),Z4584⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5299,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u27 Z1382 27) u28 28),(R (R Z6628 u64 64) u128 128),(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,(R Z2485 u128 128),Z3456⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5479,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u38 Z1742 38),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2670,Z3735⟩,⟨⟨(R u72 Z823 72),Z5780,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z2018,(R (R Z7311 u16 16) u94 94),Z2018,Z2018⟩,(R (R Z2864 u24 24) u64 64),Z4248⟩,⟨⟨(R u88 Z1124 88),Z6078,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u107 Z2238 107),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3099 u128 128),Z4673⟩⟩,⟨⟨⟨(R u12 Z155 12),Z5318,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z6730 u64 64) u128 128),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u113 Z2517 113),Z3540⟩,⟨⟨(R u14 Z478 14),Z5503,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u107 Z1815 107),(R (R Z7030 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2718 113),Z3823⟩,⟨⟨Z923,Z5812,Z923,Z923⟩,⟨Z2057,(R (R Z7363 u16 16) u94 94),Z2057,Z2057⟩,Z2947,Z4348⟩,⟨⟨(R u23 Z1167 23),Z6218,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2270 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 (R u93 Z3147 93) 109),Z4705⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5381,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1579 27),Z6865,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2555 113),Z3617⟩,⟨⟨Z618,Z5636,Z618,Z618⟩,⟨Z1863,(R (R Z7171 u64 64) u128 128),Z1863,Z1863⟩,Z2778,Z3868⟩,⟨⟨Z999,Z5854,Z999,Z999⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7386 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2984,Z4564⟩,⟨⟨Z1254,(R Z6312 u28 28),Z1254,Z1254⟩,⟨(R u109 Z2317 109),(R (R (R Z7786 u64 64) u94 94) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3209 u94 94),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5272,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1342,(R Z6552 u28 28),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7841 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3351⟩,⟨⟨(R u72 Z384 72),Z5464,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u88 Z1656 88),Z6938,(R u88 Z1656 88),(R u88 Z1656 88)⟩,Z2643,Z3707⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z5768,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u38 Z1955 38),Z7272,(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2830,Z4220⟩,⟨⟨Z1095,Z6032,Z1095,Z1095⟩,⟨(R u43 Z2222 43),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3031 107),Z4596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5303,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1450,(R (R Z6669 u64 64) u128 128),Z1450,Z1450⟩,(R u49 Z2499 49),Z3463⟩,⟨⟨(R u1 Z414 1),Z5491,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1773,(R Z7004 u94 94),Z1773,Z1773⟩,Z2674,Z3759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5784,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2038,(R (R Z7322 u16 16) u28 28),Z2038,Z2038⟩,Z2869,Z4274⟩,⟨⟨Z1131,Z6092,Z1131,Z1131⟩,⟨Z2242,(R (R Z7556 u64 64) u128 128),Z2242,Z2242⟩,(R Z3103 u128 128),Z4680⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5324,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z6774 u16 16),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u49 Z2524 49),Z3560⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5507,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),(R Z7053 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2726 113),Z3830⟩,⟨⟨Z932,Z5816,Z932,Z932⟩,⟨Z2066,(R (R Z7367 u16 16) u94 94),Z2066,Z2066⟩,Z2959,Z4362⟩,⟨⟨(R (R u23 Z1173 23) u24 24),(R Z6249 u16 16),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2276 107),(R (R Z7739 u28 28) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3163,Z4712⟩⟩,⟨⟨⟨(R u38 (R u14 Z256 14) 38),Z5403,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z6892 u94 94),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u49 Z2576 49),Z3632⟩,⟨⟨(R u109 Z657 109),Z5641,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1885,(R Z7182 u16 16),Z1885,Z1885⟩,(R Z2784 u102 102),Z3876⟩,⟨⟨(R u88 Z1016 88),Z5858,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2988,Z4568⟩,⟨⟨Z1307,Z6326,Z1307,Z1307⟩,⟨(R u109 Z2323 109),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64),Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,(R (R Z6348 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u109 Z2328 109),Z7818,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u23 Z314 23),Z5413,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u93 Z1602 93),(R (R Z6922 u16 16) u28 28),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2604 113),Z3654⟩,⟨⟨(R u14 Z676 14),Z5648,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1890,(R Z7192 u28 28),Z1890,Z1890⟩,(R u23 Z2796 23),Z3882⟩,⟨⟨(R u88 Z1027 88),Z5863,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2178 u46 46),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z2993,Z4573⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5279,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z6586 u94 94),Z1353,Z1353⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7852 u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3434⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5470,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6950 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2651,Z3715⟩,⟨⟨Z773,Z5773,Z773,Z773⟩,⟨(R (R u38 Z1965 38) u46 46),(R (R Z7298 u16 16) u94 94),(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,(R Z2838 u87 87),Z4235⟩,⟨⟨Z1104,Z6044,Z1104,Z1104⟩,⟨(R u107 Z2229 107),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3052,Z4616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5308,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z6700 u64 64) u128 128),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,(R u113 Z2509 113),Z3491⟩,⟨⟨Z455,Z5496,Z455,Z455⟩,⟨Z1781,(R (R Z7015 u64 64) u128 128),Z1781,Z1781⟩,Z2679,Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5797,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2048,(R Z7328 u16 16),Z2048,Z2048⟩,(R u88 Z2882 88),Z4329⟩,⟨⟨(R u23 Z1159 23),Z6116,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2247 43),(R Z7602 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3119 45),Z4692⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5373,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u14 Z1536 14),Z6812,(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R u49 Z2532 49),Z3578⟩,⟨⟨(R u107 Z556 107),Z5613,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1849,(R Z7098 u94 94),Z1849,Z1849⟩,(R u38 Z2750 38),Z3859⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5842,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u72 Z2084 72),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2973,Z4432⟩,⟨⟨(R u88 Z1242 88),(R Z6269 u16 16),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u45 Z2309 45),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3181 u46 46) u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5242,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1326,(R (R Z6400 u64 64) u128 128),Z1326,Z1326⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7829 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3317⟩,⟨⟨(R u72 Z331 72),Z5433,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1625,(R Z6926 u16 16),Z1625,Z1625⟩,(R u113 Z2617 113),Z3675⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z5754,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u109 Z1930 109),(R (R Z7247 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u23 Z2807 23),Z3886⟩,⟨⟨(R u88 Z1033 88),Z5867,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2203,Z7417,Z2203,Z2203⟩,Z2997,Z4581⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5284,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1358 u94 94),(R (R (R Z6598 u64 64) u94 94) u128 128),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R Z2482 u128 128),Z3451⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5475,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6967,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2665,Z3722⟩,⟨⟨(R u72 Z811 72),Z5777,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1996,(R Z7304 u16 16),Z1996,Z1996⟩,Z2852,Z4240⟩,⟨⟨Z1114,(R Z6068 u94 94),Z1114,Z1114⟩,⟨(R u107 Z2234 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3077 u28 28) u64 64),Z4664⟩⟩,⟨⟨⟨Z139,Z5312,Z139,Z139⟩,⟨(R u93 Z1503 93),(R Z6722 u94 94),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2513 113),Z3510⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5500,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u43 Z1792 43),Z7023,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2712 113),Z3774⟩,⟨⟨Z906,Z5805,Z906,Z906⟩,⟨(R u38 Z2052 38),(R (R Z7356 u16 16) u28 28),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R u113 Z2928 113),Z4334⟩,⟨⟨(R u23 Z1164 23),(R Z6169 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7619,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u109 (R u93 Z3141 93) 109),Z4700⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5378,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1572,(R Z6851 u94 94),Z1572,Z1572⟩,(R u113 Z2552 113),Z3614⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z5621,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨Z1858,Z7149,Z1858,Z1858⟩,Z2769,Z3863⟩,⟨⟨Z989,Z5849,Z989,Z989⟩,⟨(R u72 Z2094 72),(R Z7383 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2979,Z4458⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z6285 u16 16),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u109 Z2314 109),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3206 u94 94) u128 128),Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5268,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1336,(R (R Z6446 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3328⟩,⟨⟨(R u72 Z380 72),Z5440,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2636,Z3684⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u46 46),Z5758,(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,⟨(R u38 Z1949 38),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2819,Z4196⟩,⟨⟨(R u93 Z1076 93),Z5871,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u43 Z2212 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 (R u27 Z3009 27) 43),Z4585⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z6638,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,(R Z2486 u128 128),Z3458⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z5480,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1755,(R Z7001 u94 94),Z1755,Z1755⟩,Z2671,Z3737⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5781,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z2020,(R Z7314 u16 16),Z2020,Z2020⟩,(R (R Z2865 u24 24) u64 64),Z4252⟩,⟨⟨(R u88 Z1125 88),Z6080,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2239 107),(R Z7532 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3100 u128 128),Z4674⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5321,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z6764 u16 16),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u113 Z2518 113),Z3553⟩,⟨⟨Z495,Z5504,Z495,Z495⟩,⟨(R u107 Z1818 107),(R (R Z7033 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2719 113),Z3826⟩,⟨⟨Z926,Z5813,Z926,Z926⟩,⟨(R u38 Z2060 38),(R (R Z7364 u16 16) u94 94),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2953,Z4350⟩,⟨⟨(R u23 Z1168 23),Z6226,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2271 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 (R u93 Z3150 93) 109),Z4706⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5387,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1580 23),(R (R Z6873 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2556 113),Z3618⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5638,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1864,(R Z7175 u16 16),Z1864,Z1864⟩,(R Z2781 u102 102),Z3873⟩,⟨⟨Z1005,Z5855,Z1005,Z1005⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2985,Z4565⟩,⟨⟨(R Z1279 u29 29),(R Z6316 u94 94),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2320 109),(R Z7787 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3210 u94 94) u128 128),Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5273,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R Z6554 u28 28),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7842 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3352⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5466,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1657,Z6940,Z1657,Z1657⟩,Z2645,Z3708⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z5769,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u38 Z1956 38),(R (R Z7277 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2834,Z4228⟩,⟨⟨Z1100,Z6034,Z1100,Z1100⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z7454 u94 94),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,(R u107 Z3033 107),Z4600⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5304,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1452,(R (R Z6685 u64 64) u128 128),Z1452,Z1452⟩,(R u49 Z2505 49),Z3464⟩,⟨⟨(R u65 Z434 65),Z5492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1777,(R Z7005 u94 94),Z1777,Z1777⟩,Z2675,Z3760⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5785,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2043,(R (R Z7323 u16 16) u94 94),Z2043,Z2043⟩,(R u88 Z2870 88),Z4288⟩,⟨⟨(R u88 Z1133 88),Z6094,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u43 Z2243 43),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3104 u128 128),Z4682⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5325,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1518 93),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u49 Z2526 49),Z3561⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5508,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1833,(R (R Z7059 u16 16) u94 94),Z1833,Z1833⟩,Z2734,Z3831⟩,⟨⟨Z933,Z5838,Z933,Z933⟩,⟨Z2080,(R (R Z7368 u16 16) u94 94),Z2080,Z2080⟩,Z2962,Z4364⟩,⟨⟨(R u88 Z1238 88),(R (R Z6256 u16 16) u28 28),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3165,Z4716⟩⟩,⟨⟨⟨(R u38 (R u14 Z265 14) 38),Z5406,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6901 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u49 Z2579 49),Z3633⟩,⟨⟨(R u109 Z659 109),Z5643,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1886,(R Z7184 u16 16),Z1886,Z1886⟩,(R Z2785 u102 102),Z3878⟩,⟨⟨(R u88 Z1020 88),Z5859,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2155,(R Z7392 u16 16),Z2155,Z2155⟩,Z2989,Z4569⟩,⟨⟨Z1312,Z6328,Z1312,Z1312⟩,⟨(R u109 Z2324 109),(R (R (R Z7796 u64 64) u94 94) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3235 u64 64),Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5221,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,(R Z6364 u28 28),Z1317,Z1317⟩,⟨(R u109 Z2356 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u23 Z320 23),Z5414,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1608,(R (R Z6923 u16 16) u94 94),Z1608,Z1608⟩,(R u113 Z2605 113),Z3656⟩,⟨⟨(R u14 Z677 14),Z5649,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7196,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u23 Z2797 23),Z3883⟩,⟨⟨(R u88 Z1028 88),Z5864,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2180 u46 46),(R Z7402 u94 94),(R Z2180 u46 46),(R Z2180 u46 46)⟩,Z2994,Z4574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5281,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1354 u94 94),(R Z6588 u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2474,Z3436⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5471,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6962 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2659,Z3716⟩,⟨⟨Z774,Z5774,Z774,Z774⟩,⟨(R (R u38 Z1967 38) u46 46),(R Z7301 u16 16),(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,(R Z2839 u87 87),Z4236⟩,⟨⟨Z1105,Z6048,Z1105,Z1105⟩,⟨(R u107 Z2230 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3073 u64 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5309,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z6705 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,(R u113 Z2510 113),Z3493⟩,⟨⟨Z459,Z5497,Z459,Z459⟩,⟨(R Z1782 u102 102),Z7016,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2680,Z3765⟩,⟨⟨Z883,Z5798,Z883,Z883⟩,⟨Z2049,(R Z7330 u16 16),Z2049,Z2049⟩,(R u88 Z2885 88),Z4330⟩,⟨⟨(R u23 Z1160 23),Z6140,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2248 43),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3134 109),Z4693⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5375,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u14 Z1538 14),(R (R Z6817 u64 64) u128 128),(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u113 Z2549 113),Z3579⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5614,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1850,(R Z7138 u94 94),Z1850,Z1850⟩,(R u38 Z2754 38),Z3860⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5843,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u72 Z2085 72),(R Z7377 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2975,Z4444⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z6277 u16 16),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u45 Z2310 45),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3182 u46 46) u64 64),Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5243,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1327,(R Z6412 u28 28),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7831 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3319⟩,⟨⟨(R u72 Z333 72),Z5434,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),(R Z6927 u16 16),(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,Z2626,Z3680⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z5755,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u109 Z1931 109),(R (R Z7248 u28 28) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2815,Z4193⟩,⟨⟨(R u88 Z1034 88),Z5868,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2204,Z7419,Z2204,Z2204⟩,Z2998,Z4582⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u94 94),(R (R (R Z6600 u64 64) u94 94) u128 128),(R Z1359 u94 94),(R Z1359 u94 94)⟩,Z2483,Z3452⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z5477,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6970 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2668,Z3724⟩,⟨⟨(R u72 Z812 72),Z5778,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2006,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2006,Z2006⟩,(R Z2861 u64 64),Z4244⟩,⟨⟨Z1115,Z6072,Z1115,Z1115⟩,⟨(R u107 Z2235 107),(R Z7523 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3078 u28 28) u64 64),Z4668⟩⟩,⟨⟨⟨Z141,Z5314,Z141,Z141⟩,⟨(R u93 Z1506 93),Z6724,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2515 113),Z3521⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z5501,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u43 Z1793 43),(R (R Z7026 u64 64) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2713 113),Z3799⟩,⟨⟨Z908,Z5806,Z908,Z908⟩,⟨Z2054,(R (R Z7358 u16 16) u28 28),Z2054,Z2054⟩,Z2942,Z4336⟩,⟨⟨(R u23 Z1165 23),Z6174,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7622 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u109 Z3143 109),Z4703⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6852 u94 94),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u113 Z2553 113),Z3615⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z5623,(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨Z1861,(R (R Z7162 u64 64) u128 128),Z1861,Z1861⟩,Z2771,Z3864⟩,⟨⟨Z992,Z5852,Z992,Z992⟩,⟨(R u72 Z2095 72),(R Z7384 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2982,Z4468⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u109 Z2315 109),(R Z7782 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3207 u94 94) u128 128),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5270,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1337,(R (R Z6448 u64 64) u128 128),Z1337,Z1337⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7837,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3337⟩,⟨⟨(R u72 Z381 72),Z5441,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),Z6933,(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,Z2637,Z3686⟩,⟨⟨Z724,Z5759,Z724,Z724⟩,⟨(R u38 Z1950 38),(R Z7259 u94 94),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2821,Z4214⟩,⟨⟨(R u93 Z1077 93),Z5872,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u43 Z2213 43),(R (R Z7444 u28 28) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 (R u27 Z3018 27) 43),Z4586⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5301,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z6646,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,(R u49 Z2491 49),Z3460⟩,⟨⟨(R u72 Z401 72),Z5488,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1771,(R Z7002 u94 94),Z1771,Z1771⟩,Z2672,Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2021,(R Z7315 u16 16),Z2021,Z2021⟩,(R (R Z2866 u24 24) u64 64),Z4254⟩,⟨⟨Z1127,Z6086,Z1127,Z1127⟩,⟨(R u107 Z2240 107),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3101 u128 128),Z4675⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5322,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z6766 u16 16),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u113 Z2521 113),Z3557⟩,⟨⟨Z505,Z5505,Z505,Z505⟩,⟨(R u107 Z1819 107),(R (R Z7035 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2720 113),Z3828⟩,⟨⟨Z930,Z5814,Z930,Z930⟩,⟨(R u38 Z2061 38),(R (R Z7365 u16 16) u94 94),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2957,Z4352⟩,⟨⟨(R (R u23 Z1169 23) u24 24),(R (R Z6230 u64 64) u128 128),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R u107 Z2273 107),(R (R Z7688 u28 28) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 (R u93 Z3151 93) 109),Z4707⟩⟩,⟨⟨⟨Z247,Z5388,Z247,Z247⟩,⟨(R u23 Z1581 23),(R (R Z6880 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2557 113),Z3619⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5639,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1866,(R (R Z7179 u16 16) u94 94),Z1866,Z1866⟩,Z2782,Z3874⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z5856,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2986,Z4566⟩,⟨⟨(R u93 Z1287 93),Z6320,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211,Z5212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1347,Z1347⟩,⟨Z2435,(R (R Z7845 u64 64) u128 128),Z2435,Z2435⟩,Z3357⟩,⟨⟨(R u72 Z386 72),Z5467,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u88 Z1659 88),Z6941,(R u88 Z1659 88),(R u88 Z1659 88)⟩,Z2646,Z3710⟩,⟨⟨(R Z750 u11 11),Z5770,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u38 Z1959 38),(R (R Z7282 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R Z2835 u87 87),Z4230⟩,⟨⟨Z1101,(R Z6037 u16 16),Z1101,Z1101⟩,⟨(R u107 Z2226 107),(R Z7455 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107),Z4604⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5305,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1454,(R (R Z6687 u64 64) u128 128),Z1454,Z1454⟩,(R u113 Z2506 113),Z3465⟩,⟨⟨(R u65 Z437 65),Z5493,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1778 u102 102),(R Z7006 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2676,Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5786,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2044,(R Z7325 u16 16),Z2044,Z2044⟩,(R u88 Z2873 88),Z4292⟩,⟨⟨(R u88 Z1134 88),(R (R Z6098 u64 64) u128 128),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u43 Z2244 43),(R Z7598 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105,Z4684⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5326,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u14 Z1531 14),Z6786,(R u14 Z1531 14),(R u14 Z1531 14)⟩,(R u49 Z2528 49),Z3564⟩,⟨⟨(R Z510 u78 78),Z5610,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1837,(R Z7065 u16 16),Z1837,Z1837⟩,(R u38 Z2742 38),Z3849⟩,⟨⟨Z934,Z5839,Z934,Z934⟩,⟨Z2081,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z2081,Z2081⟩,Z2964,Z4429⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z6257 u16 16) u94 94),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u45 Z2306 45),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3167,Z4720⟩⟩,⟨⟨⟨(R u38 (R u14 Z267 14) 38),Z5408,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u27 Z1591 27),Z6909,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2591 49),Z3641⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5644,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1887,(R Z7185 u16 16),Z1887,Z1887⟩,(R Z2786 u102 102),Z3879⟩,⟨⟨(R u88 Z1022 88),Z5860,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2175,(R Z7393 u16 16),Z2175,Z2175⟩,Z2990,Z4570⟩,⟨⟨Z1313,Z6334,Z1313,Z1313⟩,⟨(R u109 Z2325 109),Z7800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3236 u64 64),Z5217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24869 ok24869)
