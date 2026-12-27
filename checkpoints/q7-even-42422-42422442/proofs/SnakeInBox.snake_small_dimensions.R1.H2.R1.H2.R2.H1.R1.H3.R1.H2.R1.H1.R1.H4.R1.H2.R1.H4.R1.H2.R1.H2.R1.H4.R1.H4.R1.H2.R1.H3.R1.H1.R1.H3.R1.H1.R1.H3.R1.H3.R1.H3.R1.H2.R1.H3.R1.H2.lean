import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s26597 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 810734797835190300) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 96766150443016) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547813) (lf 1071961177536184382) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 864774695835664408) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7600923336363444011038) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120437257) (lf 114358739402766) (lf 44535120437257) (lf 44535120437257)) (lf 7449747505)) (node (node (lf 1187857) (lf 900825489529700416) (lf 1187857) (lf 1187857)) (node (lf 16040583335) (lf 7822320309438543102010) (lf 16040583335) (lf 16040583335)) (node (lf 14027448521) (lf 15570763880) (lf 14027448521) (lf 14027448521)) (lf 14093884496544365527102)) (node (node (lf 204823) (lf 7600896307069098344464) (lf 204823) (lf 204823)) (node (lf 134702859493557) (lf 101166076289060) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007691) (lf 1044938478783889446) (lf 1007691) (lf 1007691)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 900814488306286620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 828759097586614280) (lf 1581121) (lf 1581121)) (node (lf 860261) (lf 140753327587436) (lf 860261) (lf 860261))) (node (node (lf 7379454317793767399556) (lf 109962102112284) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416811) (lf 7084387486198430908456) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 134150351650836) (lf 128107132035209) (lf 128107132035209)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 5829855753602429288464) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288670225) (lf 130856044576863) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632900) (lf 130854635290686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3285391)) (node (node (lf 101715094462613) (lf 864774695634042904) (lf 101715094462613) (lf 101715094462613)) (node (lf 170428463464470) (lf 1071972720931880998) (lf 170428463464470) (lf 170428463464470)) (node (lf 778271) (lf 9002812845468741419056) (lf 778271) (lf 778271)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 927847081589604380) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 7674485122781442850828) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8255266859)) (node (node (lf 15944059559941) (lf 954849988058832926) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906463941) (lf 96768029491236) (lf 15906463941) (lf 15906463941)) (lf 1103514964915290292)) (node (node (lf 12013756563) (lf 927820693310242832) (lf 12013756563) (lf 12013756563)) (node (lf 7717953587) (lf 950363984509779982) (lf 7717953587) (lf 7717953587)) (node (lf 581655) (lf 6494001601647080685604) (lf 581655) (lf 581655)) (lf 3440913)) (node (node (lf 2080595979) (lf 7822176175558769311768) (lf 2080595979) (lf 2080595979)) (node (lf 11585104751532957843482) (lf 17181376595) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 8560226095687728234544) (lf 1925349) (lf 1925349)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 7379472335485979164702) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369674949) (lf 7674638245168773726220) (lf 15369674949) (lf 15369674949)) (lf 15906676909)) (node (node (lf 9961376916589078724614) (lf 864790095440904244) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 9371783757939645825076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 12349472816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816755)) (node (node (lf 99516071190675) (lf 7822176171160722800656) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 11140751398) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 1044938478649671716) (lf 5973385241) (lf 5973385241)) (lf 3490077)) (node (node (lf 10551960965571011592206) (lf 7379535382582227583000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 1099008065611399276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258181) (lf 1098981675117740082) (lf 7047258181) (lf 7047258181)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 927828389891653660) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 127552476479496) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1044942878306795588) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 954870333587488792) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736873683535806474) (lf 7822320294045380313118) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135164195684672269221896) (lf 846770197963816974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047094321)) (node (node (lf 26939175854089) (lf 927848738507571264) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731369638) (lf 9371900854828492554298) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712273) (lf 2097336) (lf 1712273) (lf 1712273)) (lf 141304358953151)) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 103915996881045) (lf 855774095529721892) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 846773498377797674) (lf 1728715) (lf 1728715)) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 837768490630152220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 103366442156040) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047028777) (lf 1153049061109858372) (lf 7047028777) (lf 7047028777))) (node (node (lf 5033271307) (lf 116553870237724) (lf 5033271307) (lf 5033271307)) (node (lf 26941055082509) (lf 9371783751342576058408) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 9002812830075578630164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 958579)) (node (node (lf 114910844559501) (lf 7084234350616960499728) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 116010825875464) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771093) (lf 129756331606096) (lf 134704738771093) (lf 134704738771093)) (lf 3514795)) (node (node (lf 119309428007061) (lf 1143997876691763224) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 936845485086998576) (lf 106115288703129) (lf 106115288703129)) (node (lf 2097368) (lf 1098979475960266800) (lf 2097368) (lf 2097368)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 954873077803057180) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 96766418878476) (lf 581699) (lf 581699)) (lf 15906726091)) (node (node (lf 9887652997285959254020) (lf 1144021518340046878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125901) (lf 7600923344060025405484) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027366541) (lf 129753378816036) (lf 14027366541) (lf 14027366541)) (lf 139654554599654)) (node (node (lf 29139004465171) (lf 6346391609265000529936) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816485367955) (lf 950349691261059092) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023641) (lf 846770199440212004) (lf 2023641) (lf 2023641)) (lf 3178773)) (node (node (lf 12550660251) (lf 7084324427007554584600) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 129756533588076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 8707908134668730171440) (lf 1925351) (lf 1925351)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 954870333050617872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 6862999530218191224862) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302198343) (lf 1044936278015803404) (lf 5302198343) (lf 5302198343)) (lf 8523735119)) (node (node (lf 87420906365063) (lf 954862082686738484) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879669903) (lf 9371810779537410097204) (lf 11879669903) (lf 11879669903)) (node (lf 936862535504150670) (lf 127555160834096) (lf 936862535504150670) (lf 936862535504150670)) (lf 16846250171)) (node (node (lf 117108257235077) (lf 7379472327789397770256) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447603) (lf 14161428530) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777877) (lf 140750106165284) (lf 1777877) (lf 1777877)) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 7379562404179991855128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399665325) (lf 140753864646772) (lf 103916399665325) (lf 103916399665325)) (node (lf 7315693605) (lf 114361827262544) (lf 7315693605) (lf 7315693605)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 810740295393411100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 846766899026231304) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 1071971073140834384) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 107212987154460) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 6862963506918730334248) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 882808890587643918) (lf 114912455614661) (lf 114912455614661)) (lf 1657385142991847472)) (node (node (lf 44531361882121) (lf 954870336271843392) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176328683662) (lf 7822347334334842257472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 680003) (lf 15570796648) (lf 680003) (lf 680003)) (lf 1153061709118554302)) (node (node (lf 10671546503) (lf 9371846788543219826704) (lf 10671546503) (lf 10671546503)) (node (lf 6936804533563976614036) (lf 1098994318561935396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 882808892466692138) (lf 1663131) (lf 1663131)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 954862082686615580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744825) (lf 1044938476770623496) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542600) (lf 8781713142954398154832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 878304192522305566) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786292772) (lf 9371846801737359360040) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663051) (lf 1044938477575929876) (lf 1663051) (lf 1663051)) (lf 958517)) (node (node (lf 936845489248256140) (lf 9371630615761105649680) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460881) (lf 1071972718918615048) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 130857453863016) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178765)) (node (node (lf 972878684850667668) (lf 7084261376612771282968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532881048) (lf 1098994319501459506) (lf 105565532881048) (lf 105565532881048)) (node (lf 876645) (lf 1044938479454978096) (lf 876645) (lf 876645)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 711647908310794256) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331929608) (lf 1144030862041055260) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1663171) (lf 129751768203276) (lf 1663171) (lf 1663171)) (lf 16040943787)) (node (node (lf 95117487743109) (lf 927848736896958504) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 9371846803936382615596) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362766885004) (lf 17181229094) (lf 114362766885004) (lf 114362766885004)) (lf 206715971502168)) (node (node (lf 46731190542357) (lf 7379409277394614468624) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089973376486105250) (lf 116011094409236) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728663) (lf 8560081973902582349860) (lf 1728663) (lf 1728663)) (lf 3408153)) (node (node (lf 51129237020685) (lf 9371720692151699734552) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911211163) (lf 1044951124778221630) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990891) (lf 8781713125362212110384) (lf 1990891) (lf 1990891)) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 107212584484888) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716705222793) (lf 7822230222052832739358) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 1044938477039058956) (lf 15503794375) (lf 15503794375)) (lf 17114718439)) (node (node (lf 113810124972175) (lf 878307492936286266) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040468623) (lf 7822347327737772490804) (lf 16040468623) (lf 16040468623)) (node (lf 1712209) (lf 17181311024) (lf 1712209) (lf 1712209)) (lf 208915397509212)) (node (node (lf 954846693886673028) (lf 6862999522521609830416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995749) (lf 14161526846) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777817) (lf 7674638259462424887334) (lf 1777817) (lf 1777817)) (lf 3178789)) (node (node (lf 104464276209806) (lf 7600959361861928157208) (lf 104464276209806) (lf 104464276209806)) (node (lf 103916332548268) (lf 846753704886501384) (lf 103916332548268) (lf 103916332548268)) (node (lf 15906709733) (lf 1062953978012991550) (lf 15906709733) (lf 15906709733)) (lf 3539285)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 954855485616750620) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 828753600028393480) (lf 17114325179) (lf 17114325179)) (node (lf 15503777959) (lf 1071984267280367720) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 102265520603164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 9371720700947792756776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1098981672701820942) (lf 128107132035269) (lf 128107132035269)) (lf 16577896691)) (node (node (lf 10035389090457605750792) (lf 954876383787122766) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 9371900862525073948744) (lf 4362477613) (lf 4362477613)) (node (lf 1990867) (lf 2097340) (lf 1990867) (lf 1990867)) (lf 17249059008)) (node (node (lf 1261056275853262868) (lf 756688302966538264) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9002857884217955877012) (lf 950363986120392742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 1098981674580869162) (lf 6241820701) (lf 6241820701)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 927843783054671900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197728433) (lf 1153049057083326472) (lf 141300197728433) (lf 141300197728433)) (lf 128108407095464)) (node (node (lf 11476885643) (lf 900827138461597726) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 7084360466799689891884) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663115) (lf 1153025968144105492) (lf 1663115) (lf 1663115)) (lf 134705544077493)) (node (node (lf 10134659219) (lf 810727101253779472) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 950350790370050062) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 778329) (lf 17181802604) (lf 778329) (lf 778329)) (lf 3211535)) (node (node (lf 1269787) (lf 9371657641756916432920) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 127557510299752) (lf 34638576115755) (lf 34638576115755)) (node (lf 942187) (lf 140750106263600) (lf 942187) (lf 942187)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 7822176178857304195102) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 846767998806310924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 893035)) (node (node (lf 774698310208405636) (lf 927848737165393964) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884109) (lf 7084387492795500675124) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806735) (lf 104465013653546) (lf 61028331806735) (lf 61028331806735)) (lf 1040507)) (node (node (lf 46732801187861) (lf 6346436645261274316816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1071972719723921428) (lf 1482805) (lf 1482805)) (node (lf 1108004269683425430) (lf 1062950678135930916) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3522841)) (node (node (lf 1279072873654468620) (lf 7600869289869380583448) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7010609527555859234970) (lf 140751649931332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1098979476094484530) (lf 1990819) (lf 1990819)) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 837759151089598488) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 7600896314765679738910) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 96766553096206) (lf 1646665) (lf 1646665)) (lf 7449976913)) (node (node (lf 10671480967) (lf 954865386523361338) (lf 10671480967) (lf 10671480967)) (node (lf 12819193999) (lf 7600923351756606799930) (lf 12819193999) (lf 12819193999)) (node (lf 5436416017) (lf 134152364916786) (lf 5436416017) (lf 5436416017)) (lf 2089087)) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 15839420524) (lf 134702322573477) (lf 134702322573477)) (node (lf 761883) (lf 103366442401830) (lf 761883) (lf 761883)) (lf 3326245)) (node (node (lf 319523) (lf 9371873814539030609944) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 6493893499862860808200) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 1099005864776204392) (lf 16443613413) (lf 16443613413)) (lf 3359067))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 837756396002066460) (lf 1400995) (lf 1400995)) (node (lf 4228341791) (lf 12349145096) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 1098982775300456510) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 878307490654584856) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 134149948997646) (lf 57729259970569) (lf 57729259970569)) (lf 7315726417)) (node (node (lf 9346855575561) (lf 900827140743299136) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040386703) (lf 9371846811632964010042) (lf 16040386703) (lf 16040386703)) (node (lf 14027448465) (lf 15839199340) (lf 14027448465) (lf 14027448465)) (lf 141304358985975)) (node (node (lf 2080563219) (lf 7822257235954015617040) (lf 2080563219) (lf 2080563219)) (node (lf 101716973625493) (lf 116010826104868) (lf 101716973625493) (lf 101716973625493)) (node (lf 614427) (lf 1062952877293404198) (lf 614427) (lf 614427)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 927836086473162780) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028272) (lf 846773496096096264) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258185) (lf 140753461805166) (lf 7047258185) (lf 7047258185))) (node (node (lf 1138699) (lf 109964249595932) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 7379535391378320605224) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 17181081620) (lf 128107668906121) (lf 128107668906121)) (lf 16846315699)) (node (node (lf 114910844559503) (lf 6346364587667236257808) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477585) (lf 950340894362599432) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 134153170223166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443)) (node (node (lf 101715094462601) (lf 900803493189877784) (lf 101715094462601) (lf 101715094462601)) (node (lf 170427658059798) (lf 1098994318696153126) (lf 170427658059798) (lf 170427658059798)) (node (lf 17248755921) (lf 936849889374634032) (lf 17248755921) (lf 17248755921)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 954868679756480540) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 1152999579327774732) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7181262891)) (node (node (lf 24740957921293) (lf 954870333990141982) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 7600896322462261133356) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624713357) (lf 12349374500) (lf 13624713357) (lf 13624713357)) (lf 134705476960436)) (node (node (lf 7748434236364146507923) (lf 954842291477118992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1071972719321268238) (lf 3959840787) (lf 3959840787)) (node (lf 12617996333166321254422) (lf 828753601907441700) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3457297)) (node (node (lf 3959676955) (lf 9371702677753190219800) (lf 3959676955) (lf 3959676955)) (node (lf 11585104749883086422042) (lf 116011228954686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1990885) (lf 8707800048277673082928) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 900827137522073616) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 7600833264370896437278) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295801989) (lf 8707655913298387664908) (lf 14295801989) (lf 14295801989)) (lf 130307833233580)) (node (node (lf 9961593089371192508422) (lf 900818892459933748) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488437388) (lf 7379562419573154644020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 12617908272) (lf 131405666967695) (lf 131405666967695)) (lf 17114816747)) (node (node (lf 117108257235091) (lf 9371702673355143708688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460461703204) (lf 14161362986) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 729161) (lf 1062952877159186468) (lf 729161) (lf 729161)) (lf 3522845)) (node (node (lf 10551960982613777399830) (lf 7600896311467144855576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 140753327775852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 140750106279986) (lf 7047258149) (lf 7047258149)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 954849988058529820) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 17180983304) (lf 12953575611) (lf 12953575611)) (node (lf 16040927463) (lf 1071964476071067716) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 1144003925751349272) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 9371846796239801221150) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527523827993837576) (lf 7674638246268285353998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1657385143260479568)) (node (node (lf 44531361898505) (lf 954868679756480547) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071953479747289230) (lf 7600959383852160712768) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14027399313) (lf 12752224318) (lf 14027399313) (lf 14027399313)) (lf 141304358887615)) (node (node (lf 10671562903) (lf 7822284257551779889168) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460773) (lf 1044951123033391140) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056403) (lf 7674638261661448142890) (lf 2056403) (lf 2056403)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 864790088797028380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475369008) (lf 1044936277747367944) (lf 21475369008) (lf 21475369008)) (node (lf 7047028777) (lf 8707908152260916215888) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885804043) (lf 116561319460892) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 103366442254356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852679221)) (node (node (lf 792713258540826760) (lf 7379382255796850196496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686289) (lf 116011094310920) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 130855843250256) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 119309428007049) (lf 6346391613663047041048) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973658265) (lf 116010826219570) (lf 101716973658265) (lf 101716973658265)) (node (lf 2097360) (lf 855787295105073200) (lf 2097360) (lf 2097360)) (lf 3506487))) (node (node (node (lf 7231862348606289805445) (lf 734170311808974864) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 1144024264971190300) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 12349177868) (lf 614467) (lf 614467)) (lf 15906726059)) (node (node (lf 95117487743115) (lf 837761900606865448) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 7822284272944942678060) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906513037) (lf 134151425392676) (lf 15906513037) (lf 15906513037)) (lf 206715971502168)) (node (node (lf 46731190509587) (lf 6641539514444890226704) (lf 46731190509587) (lf 46731190509587)) (node (lf 133603213615283) (lf 950350790772703252) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777815) (lf 828759099465662500) (lf 1777815) (lf 1777815)) (lf 3227925)) (node (node (lf 12550627475) (lf 7379472332187444281368) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 130856045215854) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 8781695110963702595632) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 1122313) (lf 1144003925214478352) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 7084360459103108497438) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912811079) (lf 1062950676525318156) (lf 6912811079) (lf 6912811079)) (lf 140203773485263)) (node (node (lf 9731956871) (lf 1144013272338382900) (lf 9731956871) (lf 9731956871)) (node (lf 16040468651) (lf 7600959377255090946100) (lf 16040468651) (lf 16040468651)) (node (lf 1071971074416656526) (lf 129754184122416) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1144052310303654074)) (node (node (lf 117110136316053) (lf 7600833256674315042832) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 1728696) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368585) (lf 846770199574429734) (lf 14564368585) (lf 14564368585)) (lf 3473695)) (node (node (lf 105014032031895) (lf 7600923333064909127704) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557138605) (lf 5239505895649074839560) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852564549) (lf 127555966795880) (lf 7852564549) (lf 7852564549)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 837761893560287260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 7231862342004387381256) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 1098992670905106512) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 92369915805724) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 7084324435803647606824) (lf 102815948431499) (lf 102815948431499)) (node (lf 110514274869385) (lf 936852086116188174) (lf 110514274869385) (lf 110514274869385)) (lf 1657384043480219696)) (node (node (lf 44533509398541) (lf 1144019869408149568) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 9371873836529263165504) (lf 1450033) (lf 1450033)) (node (lf 942163) (lf 15839232108) (lf 942163) (lf 942163)) (lf 1153061708850118846)) (node (node (lf 1253401) (lf 7822347307946563190800) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 950357389050527782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056347) (lf 936852087995236394) (lf 2056347) (lf 2056347)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 1144013269854748700) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 1062952875280138248) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541542568) (lf 8781713156148537688168) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624254603) (lf 864780749256523806) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786292748) (lf 9371873823335123632168) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7181295691) (lf 1098981673104474132) (lf 7181295691) (lf 7181295691)) (lf 7852433461)) (node (node (lf 936845489248256136) (lf 711647907975233552) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766697) (lf 116011094343692) (lf 106114751766697) (lf 106114751766697)) (node (lf 9002984002601856041108) (lf 134155988795496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 7969822186296669536392) (lf 7379409281792660979736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716906541208) (lf 14161510584) (lf 101716906541208) (lf 101716906541208)) (node (lf 942181) (lf 1062952877964492848) (lf 942181) (lf 942181)) (lf 3440955))) (node (node (node (lf 2617368583) (lf 734173610343907344) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 6346436652957855711262) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 134149814779916) (lf 1613893) (lf 1613893)) (lf 16846250155)) (node (node (lf 9731940485) (lf 954855485616971816) (lf 9731940485) (lf 9731940485)) (node (lf 130304812916909) (lf 7822347323339725979692) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756332376204) (lf 96768432144426) (lf 129756332376204) (lf 129756332376204)) (lf 25233784920)) (node (node (lf 46732801155093) (lf 7600770206279531741200) (lf 46732801155093) (lf 46732801155093)) (node (lf 1089970077883973778) (lf 950363984912433172) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023623) (lf 9002812838871671652388) (lf 2023623) (lf 2023623)) (lf 3424537)) (node (node (lf 1279038238836817932) (lf 6862999526919656341528) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138001528610987) (lf 1062965523287736382) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925315) (lf 1153055656837546032) (lf 1925315) (lf 1925315)) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 734173610880778264) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521225897) (lf 9371756724247253647390) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 1062952875548573708) (lf 13490512007) (lf 13490512007)) (lf 17114718415)) (node (node (lf 13892722831) (lf 900822190994817082) (lf 13892722831) (lf 13892722831)) (node (lf 12819194023) (lf 9371873829932193398836) (lf 12819194023) (lf 12819194023)) (node (lf 5436465225) (lf 12349489202) (lf 5436465225) (lf 5436465225)) (lf 208915397443676)) (node (node (lf 954862087250813074) (lf 7084360451406527102992) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995733) (lf 13959323728) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564270233) (lf 8560081975002093977638) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 104464276177038) (lf 7822320290746845429784) (lf 104464276177038) (lf 104464276177038)) (node (lf 105565801316524) (lf 7231754255613330292744) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443580645) (lf 1098982775032021054) (lf 16443580645) (lf 16443580645)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 1144006672784883740) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200551866527) (lf 846767998537875464) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266164902) (lf 1099005865044639848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 107214866432028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 6862999535715749363752) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 12349243412) (lf 114912455598217) (lf 114912455598217)) (lf 16846332147)) (node (node (lf 10035389090457605734408) (lf 1144027568137027662) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 9371900865823608832078) (lf 3288702993) (lf 3288702993)) (node (lf 1728659) (lf 114361960628286) (lf 1728659) (lf 1728659)) (lf 3162371)) (node (node (lf 1261056275853262856) (lf 774702701744455704) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9002857885867424645268) (lf 950367284655325222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761885) (lf 140750106214442) (lf 761885) (lf 761885)) (lf 3277107))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 954865381221548060) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 78074720927756) (lf 141300197695665) (lf 141300197695665)) (lf 7449976939)) (node (node (lf 13624500363) (lf 927848736225869854) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 7379508371979579588652) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415749) (lf 1153049057888632852) (lf 14027415749) (lf 14027415749)) (lf 134706416615636)) (node (node (lf 10403094675) (lf 837748699420655632) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 950357387439915022) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 134156391448686) (lf 729159) (lf 729159)) (lf 3244303)) (node (node (lf 2080612379) (lf 6346436649659320827928) (lf 2080612379) (lf 2080612379)) (node (lf 32439015923739) (lf 129756533555308) (lf 32439015923739) (lf 32439015923739)) (node (lf 876611) (lf 7674701315354766327856) (lf 876611) (lf 876611)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222823) (lf 9371702681051725103134) (lf 101716705222823) (lf 101716705222823)) (node (lf 14295834821) (lf 846770197829599244) (lf 14295834821) (lf 14295834821)) (lf 893029)) (node (node (lf 1171471) (lf 954857684640227372) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 7379535397975390371892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 127554758180906) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007731)) (node (node (lf 83417800140907063963435012) (lf 6862945479326081286160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 1098994317488193556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 855787294299766820) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 10478164980977407000588) (lf 7822230218754297856024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029098) (lf 1071984262045827155) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1597603) (lf 855787295239290930) (lf 1597603) (lf 1597603)) (lf 3539273))) (node (node (node (lf 79791760605864921497911300) (lf 878304192119652376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 7822257243650597011486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 12349194254) (lf 44535120453701) (lf 44535120453701)) (lf 7449976881)) (node (node (lf 13892706439) (lf 954870335869190202) (lf 13892706439) (lf 13892706439)) (node (lf 16040583339) (lf 7822284280641524072506) (lf 16040583339) (lf 16040583339)) (node (lf 14027448521) (lf 1540280) (lf 14027448521) (lf 14027448521)) (lf 1720444884832075870)) (node (node (lf 1677910035) (lf 9371756716550672252944) (lf 1677910035) (lf 1677910035)) (node (lf 134702322573461) (lf 15973638254) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 1044936279760633894) (lf 680011) (lf 680011)) (lf 3162407)) (node (node (lf 352291) (lf 9371900836136794882072) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 846754804398145544) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 1071986466035187820) (lf 15906676933) (lf 15906676933)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 864777994168942620) (lf 1466531) (lf 1466531)) (node (lf 8523341883) (lf 12617580552) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 140750240579646) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 900827138058944536) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994520700901422022666) (lf 9371810767442782191646) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729796874249) (lf 846766899428884494) (lf 57729796874249) (lf 57729796874249)) (lf 7315726385)) (node (node (lf 26939175854093) (lf 927847087293972544) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583311) (lf 7822347331036307374138) (lf 16040583311) (lf 16040583311)) (node (lf 1712329) (lf 15973417070) (lf 1712329) (lf 1712329)) (lf 141304358985919)) (node (node (lf 2080563207) (lf 9371783738148436525072) (lf 2080563207) (lf 2080563207)) (node (lf 134702591025317) (lf 116011094540324) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007643) (lf 1071960076548161574) (lf 1007643) (lf 1007643)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 954857684640038940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 21475369022) (lf 8560081958509419560968) (lf 21475369022) (lf 21475369022)) (node (lf 860233) (lf 140753864458356) (lf 860233) (lf 860233))) (node (node (lf 1006739467) (lf 113262784528412) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 7600896320263237877800) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 9002776801278559600660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224480056519836713138)) (node (node (lf 97316510998665) (lf 6641512492847125954576) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215908654132547092496) (lf 950349690455752712) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771141) (lf 17181474884) (lf 134704738771141) (lf 134704738771141)) (lf 3326211)) (node (node (lf 101715094446217) (lf 927825091356753944) (lf 101715094446217) (lf 101715094446217)) (node (lf 170428463366166) (lf 140751649685542) (lf 170428463366166) (lf 170428463366166)) (node (lf 17181638864) (lf 1044936280431722544) (lf 17181638864) (lf 17181638864)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119024) (lf 90169349013516) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960235)) (node (node (lf 80999653353768227677749252) (lf 1144001175226703902) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 9371783753541599313964) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906463885) (lf 12617809956) (lf 15906463885) (lf 15906463885)) (lf 17114783987)) (node (node (lf 1220629) (lf 1143993478645252112) (lf 1220629) (lf 1220629)) (node (lf 7718002739) (lf 1098994317085540366) (lf 7718002739) (lf 7718002739)) (node (lf 1777875) (lf 846768000416923684) (lf 1777875) (lf 1777875)) (lf 3490065)) (node (node (lf 10671579283) (lf 6641602569237720039448) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559979) (lf 116011631607876) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876163) (lf 8781587024572645507120) (lf 1876163) (lf 1876163)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 927848735286345744) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222821) (lf 7822194193255813709854) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670170696942895236) (lf 1153018271025725452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999)) (node (node (lf 87420906365067) (lf 927848737702264884) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879669927) (lf 7600923348458071916596) (lf 11879669927) (lf 11879669927)) (node (lf 131405532684431) (lf 104465416306736) (lf 131405532684431) (lf 131405532684431)) (lf 17114816699)) (node (node (lf 117110136283283) (lf 6862963493724590800912) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387172460461703188) (lf 14161412144) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973286937) (lf 1071960076413943844) (lf 5973286937) (lf 5973286937)) (lf 3359007)) (node (node (lf 10551960982613777399822) (lf 7822257240352062128152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557187765) (lf 1099009165123027054) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 104466222612542) (lf 7852630117) (lf 7852630117)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1144001175226662940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691405471) (lf 6125057697579801018376) (lf 106115691405471) (lf 106115691405471)) (node (lf 16577798375) (lf 1044949475376562256) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 1144021517937393688) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550774955) (lf 7822347315643144585246) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877768) (lf 1153018271159943182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1657385143260479536)) (node (node (lf 44533509398543) (lf 954868685058244672) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176731369614) (lf 7822320312737077985344) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728595) (lf 13154877508) (lf 1728595) (lf 1728595)) (lf 140204578889919)) (node (node (lf 10268893319) (lf 9371810759746200797200) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460757) (lf 1062965521542905892) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728667) (lf 103366442434602) (lf 1728667) (lf 1728667)) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 900818886352863260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421881) (lf 882808890184990728) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608430249) (lf 8781695128555888640080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 139648916504604) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 7822284270745919422504) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 1098979474081218580) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 958565)) (node (node (lf 936828446616682632) (lf 7600743184681767469072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460905) (lf 950367282642059272) (lf 12953460905) (lf 12953460905)) (node (lf 1098997070630109380) (lf 134154378182736) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178761)) (node (node (lf 828746454143238280) (lf 6641539518842936737816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 116011094655026) (lf 106115288604825) (lf 106115288604825)) (node (lf 17181638864) (lf 882808892869345328) (lf 17181638864) (lf 17181638864)) (lf 3522871))) (node (node (node (lf 1105927) (lf 89619861569552) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 954876376337989660) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 12617613324) (lf 1614019) (lf 1614019)) (lf 16846282987)) (node (node (lf 9731940491) (lf 878304193193394216) (lf 9731940491) (lf 9731940491)) (node (lf 97318390243469) (lf 7600959372857044434988) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906414733) (lf 12617826342) (lf 15906414733) (lf 15906414733)) (lf 25233883240)) (node (node (lf 15944596496389) (lf 6862900443329807499280) (lf 15944596496389) (lf 15944596496389)) (node (lf 133603213598867) (lf 950357387842568212) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728711) (lf 846773497975144484) (lf 1728711) (lf 1728711)) (lf 3277077)) (node (node (lf 12550627467) (lf 7600833261072361553944) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 134154580099188) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 9003056039848619868208) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 13745036271623) (lf 1144021517400522768) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160357) (lf 7379508364282998194206) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 882808890453426188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114718443)) (node (node (lf 113809185431687) (lf 1144021519816441908) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879637135) (lf 7822320306140008218676) (lf 11879637135) (lf 11879637135)) (node (lf 1071971074416623758) (lf 130853695766576) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711434936395595868)) (node (node (lf 117110136283269) (lf 7822194185559232315408) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1728700) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368537) (lf 828759099599880230) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 87421510402190) (lf 7822284261949826400280) (lf 87421510402190) (lf 87421510402190)) (node (lf 105565801365684) (lf 76974940848136) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852564517) (lf 130854501679214) (lf 7852564517) (lf 7852564517)) (lf 3473749)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 864783491727163420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117023) (lf 8560027915313891016712) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911015) (lf 140751448539216) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261243017) (lf 94568939094044) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550758539) (lf 7600833269868454576168) (lf 12550758539) (lf 12550758539)) (node (lf 114912455614601) (lf 1044938477173276686) (lf 114912455614601) (lf 114912455614601)) (lf 7852679219)) (node (node (lf 44533509398537) (lf 954873085252239432) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288703017) (lf 9371900858127027437632) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 15973449838) (lf 1745107) (lf 1745107)) (lf 1148555360443678910)) (node (node (lf 1261021641035644936) (lf 9371900831738748370960) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9002857885867424759956) (lf 116010826121254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 137453047988378) (lf 1044938479052324906) (lf 137453047988378) (lf 137453047988378)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 864793387331960860) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 1071960074534895624) (lf 106115557171377) (lf 106115557171377)) (node (lf 1049465172316979368) (lf 1153055660595642472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 878307491057238046) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786243596) (lf 9371900844932887904296) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695947) (lf 140750106034196) (lf 1695947) (lf 1695947)) (lf 7852433461)) (node (node (lf 936845489248239752) (lf 756683904920027152) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318390276241) (lf 950340894765252622) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098995421161226388) (lf 17181769832) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 972878684850667656) (lf 7600770210677578252312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532782744) (lf 116011228921918) (lf 105565532782744) (lf 105565532782744)) (node (lf 827459) (lf 1071960077219250224) (lf 827459) (lf 827459)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 711647910458277904) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335525) (lf 6862945487022662680606) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940559313576148996) (lf 846766899294666764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9224444023324234301610)) (node (node (lf 11611021453) (lf 810742501865848876) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884133) (lf 9371873825534146887724) (lf 130304812884133) (lf 130304812884133)) (node (lf 129755929673868) (lf 12349423658) (lf 129755929673868) (lf 129755929673868)) (lf 206715971502168)) (node (node (lf 29139004465157) (lf 7822131135164449013776) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929061900174174208146) (lf 950367283447365652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1630359) (lf 103366442385444) (lf 1630359) (lf 1630359)) (lf 3473689)) (node (node (lf 10478164980977407000588) (lf 7084360455804573614104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102816351084699) (lf 1071972722542493758) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 103366442500146) (lf 1925283) (lf 1925283)) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289417) (lf 7084387480700872769566) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 1098981672567603212) (lf 13893165191) (lf 13893165191)) (lf 1144045712696983758)) (node (node (lf 10671480971) (lf 900827140340645946) (lf 10671480971) (lf 10671480971)) (node (lf 11476983951) (lf 9371900851529957670964) (lf 11476983951) (lf 11476983951)) (node (lf 44535523123217) (lf 12617924658) (lf 44535523123217) (lf 44535523123217)) (lf 1711434936395595868)) (node (node (lf 954862087049461892) (lf 7379508356586416799760) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460787) (lf 15570108499) (lf 134702859460787) (lf 134702859460787)) (node (lf 761931) (lf 8707655927592038826022) (lf 761931) (lf 761931)) (lf 3227941)) (node (node (lf 855771350710796430) (lf 9371846792941266337816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1152998479547695112) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1098992670636671056) (lf 15638241477) (lf 15638241477)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 837764092583575580) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 8560036922513145774088) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 140753059151976) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 105564055535644) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 7379508369780556333096) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 12617678868) (lf 119310502109321) (lf 119310502109321)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 116009617580070) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 127556100358206) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 1261056275853246472) (lf 810731499300290584) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4228276263) (lf 1044951123167608870) (lf 4228276263) (lf 4228276263)) (node (lf 778319) (lf 7674647272159237783600) (lf 778319) (lf 778319)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 1144016568389681180) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194305118384) (lf 6493893502061884063756) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742763)) (node (node (lf 1155085) (lf 954849988058570782) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 7822230229749414133804) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513099) (lf 1153055654958497812) (lf 15906513099) (lf 15906513099)) (lf 134706416615604)) (node (node (lf 12013707411) (lf 864770297587531792) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 116010825924622) (lf 3959857203) (lf 3959857203)) (node (lf 729111) (lf 17181818990) (lf 729111) (lf 729111)) (lf 3375377)) (node (node (lf 3959660571) (lf 6862945483724127797272) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 130856045183086) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 8707718983484380266544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 6641602572536254922782) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369576645) (lf 828759097855049740) (lf 15369576645) (lf 15369576645)) (lf 892973)) (node (node (lf 43432789811215) (lf 837768497676632116) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488486564) (lf 7600896326860307644468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 129753781469226) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1007675)) (node (node (lf 83418980840614172431630340) (lf 7084306408210998558736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 140751649538068) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 882808892064038948) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 1279072873654419468) (lf 9371756720948718764056) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227824150620029082) (lf 1071984268823871592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 1044938479589195826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 864774695634100248) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 9371783745845017919518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 12617629710) (lf 40136939708425) (lf 40136939708425)) (lf 7449944145)) (node (node (lf 13892837519) (lf 1144016570873266234) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 9371810782835944980538) (lf 16040419471) (lf 16040419471)) (node (lf 1712335) (lf 12752191550) (lf 1712335) (lf 1712335)) (lf 1720444884831944766)) (node (node (lf 2080579607) (lf 7084387473004291375120) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 950350791846445092) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007699) (lf 882808892198256678) (lf 1007699) (lf 1007699)) (lf 3211559)) (node (node (lf 417827) (lf 756691601501437980) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 1152999579059339272) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 140753864425588) (lf 15906676901) (lf 15906676901)) (lf 3490139))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 900806791724777500) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 114358336749576) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047274535) (lf 936856487249707076) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 927848735823216664) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380184383522) (lf 7600959365160463040542) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485877828) (lf 846767998940528654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315529777)) (node (node (lf 44531361898509) (lf 927847081589628992) (lf 44531361898509) (lf 44531361898509)) (node (lf 855780697633505422) (lf 9371873833230728282170) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14027399313) (lf 16376070260) (lf 14027399313) (lf 14027399313)) (lf 141304358953199)) (node (node (lf 253975) (lf 7379562399781945344016) (lf 253975) (lf 253975)) (node (lf 134702591025301) (lf 950363985986175012) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 1098981674312433702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 1144008871808172060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 1153018270757289992) (lf 175926223028272) (lf 175926223028272)) (node (lf 860201) (lf 1153055657777070142) (lf 860201) (lf 860201))) (node (node (lf 2885787659) (lf 116559171977244) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 7822257249148155150376) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 9002803822876323872788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2007157)) (node (node (lf 114908697043081) (lf 6862873421732043227152) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686313) (lf 950350789967396872) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 127557308317776) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 119307280490633) (lf 954846689523630104) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703145) (lf 116011094638640) (lf 106115288703145) (lf 106115288703145)) (node (lf 1769680) (lf 1062950678941237296) (lf 1769680) (lf 1769680)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 927851479636181020) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 93467883945996) (lf 565315) (lf 565315)) (lf 16846266603)) (node (node (lf 9887652990688889487364) (lf 1144001175226966046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884139) (lf 7379562415175108132908) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906513093) (lf 104464611000356) (lf 15906513093) (lf 15906513093)) (lf 17114783975)) (node (node (lf 15944596496403) (lf 6198817656675055681552) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 140751649488910) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777863) (lf 8560036937906308562980) (lf 1777863) (lf 1777863)) (lf 3522833)) (node (node (lf 10671579275) (lf 6862963498122637312024) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648939) (lf 127557510332520) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 9002947953457562779696) (lf 1876131) (lf 1876131)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 954852740864573456) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 9371720695450234617886) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 103366442188812) (lf 1630279) (lf 1630279)) (lf 7449927759)) (node (node (lf 9731956875) (lf 954862087988478004) (lf 9731956875) (lf 9731956875)) (node (lf 12819243179) (lf 7822284277342989189172) (lf 12819243179) (lf 12819243179)) (node (lf 1071971074416656582) (lf 114361021104176) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16846315707)) (node (node (lf 99516071190661) (lf 7084324422609508073488) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387172460461588500) (lf 11946057778) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 729113) (lf 1098981674178215972) (lf 729113) (lf 729113)) (lf 3408159)) (node (node (lf 10551960982613777367054) (lf 9371783742546483036184) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115557187757) (lf 140753461993582) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 107764757495876) (lf 7315693637) (lf 7315693637)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 774711497837576220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200686117051) (lf 6493992579054663139336) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257863) (lf 1062963873886077008) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 89620801110044) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 9371900839435329765406) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 103366442205198) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1657385143260282928)) (node (node (lf 26939175837705) (lf 954868679756505152) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176731336846) (lf 9371846814931498893376) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 696403) (lf 13960183888) (lf 696403) (lf 696403)) (lf 1153061709118619838)) (node (node (lf 10671546515) (lf 7822320286348798918672) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 1071972720797663268) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1044936280029069354) (lf 2056395) (lf 2056395)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 927840484519739420) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 936852085713534984) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108474212521) (lf 1153049061915164752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403029131) (lf 139651063988252) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 7822320299542938452008) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 855787293226024980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 958549)) (node (node (lf 7674638247921714299016) (lf 7822104113566684741648) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879653521) (lf 1062965519663857672) (lf 11879653521) (lf 11879653521)) (node (lf 972894631594852500) (lf 129757942218856) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227913)) (node (node (lf 972861642219094152) (lf 6862900447727854010392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565532881064) (lf 1071972721737187378) (lf 105565532881064) (lf 105565532881064)) (node (lf 843877) (lf 936852088397889584) (lf 843877) (lf 843877)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 107212047613968) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 1144027563506122780) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 114358605185036) (lf 1630403) (lf 1630403)) (lf 16040943819)) (node (node (lf 11610988683) (lf 864783498371137576) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332376260) (lf 127554489745446) (lf 129756332376260) (lf 129756332376260)) (lf 25233883224)) (node (node (lf 29139004497941) (lf 7084261372214724771856) (lf 29139004497941) (lf 29139004497941)) (node (lf 837768498751226002) (lf 116010825973780) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635)) (lf 3375385)) (node (node (lf 837756402512576650) (lf 7822194189957278826520) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 17181597884) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892515) (lf 1153049059767681072) (lf 1892515) (lf 1892515)) (lf 3293511))) (node (node (node (lf 22541666164743) (lf 89620398440472) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447385737) (lf 7600869293167915466782) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 936852085981970444) (lf 13893181639) (lf 13893181639)) (lf 140203773452495)) (node (node (lf 10671497359) (lf 864793393975787578) (lf 10671497359) (lf 10671497359)) (node (lf 16040468647) (lf 9371846808334429126708) (lf 16040468647) (lf 16040468647)) (node (lf 1071970524325265550) (lf 134152230699056) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 208915397509228)) (node (node (lf 810731505810817156) (lf 9371720687753653223440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 12751364158) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777865) (lf 846773498109362214) (lf 1777865) (lf 1777865)) (lf 3522847)) (node (node (lf 104464276209814) (lf 9371810764144247308312) (lf 104464276209814) (lf 104464276209814)) (node (lf 105565801365676) (lf 6493884492663606050824) (lf 105565801365676) (lf 105565801365676)) (node (lf 6778560549) (lf 134153036562548) (lf 6778560549) (lf 6778560549)) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 900812289282998300) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 6494001586253917896712) (lf 12819325087) (lf 12819325087)) (node (lf 16577781927) (lf 1062977068025610344) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 98966985670684) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772115115) (lf 7822194198753371848744) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147913) (lf 1062952875682791438) (lf 128106595147913) (lf 128106595147913)) (lf 13651140117478999998514)) (node (node (lf 10035389090457605750796) (lf 1144024269602144328) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 7822347338732888768584) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 16376103028) (lf 1728707) (lf 1728707)) (lf 17249067201)) (node (node (lf 10330573011789929414664) (lf 711652306021744664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9002839869819446395028) (lf 116011094556710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761941) (lf 1062952877561839658) (lf 761941) (lf 761941)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 900822184887795740) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 140750105935880) (lf 141300197728441) (lf 141300197728441)) (lf 128108541313192)) (node (node (lf 11476787339) (lf 900809546275553310) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 6862999537914772619308) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 9002866873271107174420) (lf 1925323) (lf 1925323)) (lf 134706483601589)) (node (node (lf 3422724115) (lf 774698303697944592) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 950349690858405902) (lf 106114751766673) (lf 106114751766673)) (node (lf 729171) (lf 130857722298476) (lf 729171) (lf 729171)) (lf 3162383)) (node (node (lf 972878684850651272) (lf 7822131139562495524888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1531963) (lf 116011631575108) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1098981674983522352) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 878288798419763216) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7231862344203410636812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613)) (node (node (lf 11610988677) (lf 837764099630121004) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756332327052) (lf 12617859114) (lf 129756332327052) (lf 129756332327052)) (lf 2056315)) (node (node (lf 46731190509573) (lf 9371657637358869921808) (lf 46731190509573) (lf 46731190509573)) (node (lf 1089973376418857106) (lf 1044951121959649300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 1044936279626416164) (lf 2023575) (lf 2023575)) (lf 3490073)) (node (node (lf 1279072873654468628) (lf 7379508360984463310872) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001260109995) (lf 1098994320306765886) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1062950679075455026) (lf 1990851) (lf 1990851)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 810737553325326360) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160329) (lf 7379535385880762466334) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 140750105968652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976937)) (node (node (lf 13892706443) (lf 927848738104918074) (lf 13892706443) (lf 13892706443)) (node (lf 16040419495) (lf 7379562422871689527354) (lf 16040419495) (lf 16040419495)) (node (lf 5436465169) (lf 104465550524466) (lf 5436465169) (lf 5436465169)) (lf 208914994790492)) (node (node (lf 954862087250813060) (lf 7600869285471334072336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 15570985064) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007709) (lf 9002812839971183280166) (lf 1007709) (lf 1007709)) (lf 3309861)) (node (node (lf 303139) (lf 7822347312344609701912) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 78074452492296) (lf 4362592315) (lf 4362592315)) (node (lf 15638241445) (lf 1062977067757174888) (lf 15638241445) (lf 15638241445)) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 864785690750451740) (lf 99517413499013) (lf 99517413499013)) (node (lf 1144019871287689374) (lf 846770197561163784) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 860263) (lf 1099008064067895404) (lf 860263) (lf 860263))) (node (node (lf 7379454317793767399558) (lf 107215269134364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 9371756729744811786280) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 114359142055956) (lf 128106595131529) (lf 128106595131529)) (lf 16846348531)) (node (node (lf 97316511015053) (lf 684626310076760080) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477609) (lf 116011228192830) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 129755123646526) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 84122774184073) (lf 837753097467166744) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228276247) (lf 1062965521677123622) (lf 4228276247) (lf 4228276247)) (node (lf 1040479) (lf 8707664940288851722288) (lf 1040479) (lf 1040479)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 900825483422728220) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 846754804666581004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449960491)) (node (node (lf 15944059559947) (lf 954852741804097566) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059301) (lf 9371756731943835041836) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027415693) (lf 93469494558756) (lf 14027415693) (lf 14027415693)) (lf 134706416484532)) (node (node (lf 12013723795) (lf 900799095143366672) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 116011094360078) (lf 3557187603) (lf 3557187603)) (node (lf 679959) (lf 17181868148) (lf 679959) (lf 679959)) (lf 3408145)) (node (node (lf 2080595987) (lf 7084306412609045069848) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957909018) (lf 134154580066420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 7674728336952530599984) (lf 1892581) (lf 1892581)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 864780748316999696) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 7084324430306089467934) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495621) (lf 846773496364531724) (lf 13490495621) (lf 13490495621)) (lf 15906726061)) (node (node (lf 43432789794823) (lf 864790088797028387) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486540) (lf 7822257255745224917044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 134151828045866) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523833403)) (node (node (lf 83418980840616371454885892) (lf 7379454313390888255504) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412501) (lf 14161313828) (lf 64324987412501) (lf 64324987412501)) (node (lf 729173) (lf 936852087592583204) (lf 729173) (lf 729173)) (lf 3440925)) (node (node (lf 1302559) (lf 7084387477402337886232) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 1099005866588143720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1062952878098710578) (lf 7852597349) (lf 7852597349)) (lf 3408207))) (node (node (node (lf 92918464454791) (lf 864780748853870616) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 7379562407478526738462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 104463134605326) (lf 57729796874309) (lf 57729796874309)) (lf 7449944113)) (node (node (lf 7600770206283894702214) (lf 1144021520219095098) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 7600959380553625829434) (lf 12819161231) (lf 12819161231)) (node (lf 14027448465) (lf 13960151120) (lf 14027448465) (lf 14027448465)) (lf 1720444884026638398)) (node (node (lf 1677910023) (lf 7379535378184181071888) (lf 1677910023) (lf 1677910023)) (node (lf 103916265447573) (lf 950357388916310052) (lf 103916265447573) (lf 103916265447573)) (node (lf 679963) (lf 936852087726800934) (lf 679963) (lf 679963)) (lf 3326247)) (node (node (lf 1351843) (lf 774706000279355420) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 91268592222216) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 1044939579771912254) (lf 16443547845) (lf 16443547845)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p26597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc2914ecb8b36159c3578f0e884f3b2c2134f6d828a075a7b5c56d1e4d1fa629187e90fde20cc401881f108220e436586fb0cee1bb2043ce59103d01f6043807d00411e9e1d083bf0f4e1ec641987b08f4b20fc3d24f698cda3c927b3cf0310393d9623487f3907e1fcc2a14f258d8a1b1c2ee4ecf87fa3b3c7924f638b0a3bf27b0c6a70d9d3d6e3128d008f831f0c3e04a97883a1c62549c8450fc7204c3f14a5380ea066a507c7bd13770c8c2154959941e25645298187152615c42b489bb152a2a5a54cc15103312a4e50781bb1da22a4c79e8f5b15313cf62d084091e793d7635886ce92b3283c4ac85710ad226ec54b8f4583022a562cc81510d5e3b82548c59f1e8925665078a9515323d6c5078a9515322a4c4ac8a911e9b0fbc1fb841d1a152566549841b039238fc76181f10aae0ed479480ef05e225641918ce09e570fdc2124a959eba1b64795883f107a2a52795c59b0eb620bc7a68a91037a075c37881450d4e1abc7954f4d8e9e20747a1840d1d8605e42a889bb0ace38e40cc86a71e993d7e2cf86d90df93d7654983ff1e722a440e48f5d082e07ba7aec18b076a105c67e4f5b8e2e16a27acc5091cf538fe20d8e3e8a6305ac2984f578ac618943694f558a3216527a9c6110c693d4605980209e9f1b6477e4f4d828a05442988a969e97053c0eb4a958b3e1bf437d83f5080a19a45488a951e9307247a3c0fd03e13d1620286fc9e7b1b6479e8c569e87103471f476f8f861dba7a0c5090b4d1ea641187a89e7f208c3a94f09907e3c2279ec3db1df93cee41988310de53ce636f8efe9e6f3b3c0f14eff87fe3be677c8efe9d973b2c41e4f35882e38fa799c4171d85105620a8f3183de164c3874f2f8dc61b842ee4f2d8a321b843524f2b9e4e2a5a794c6e508361c52793c5150a6114b622d852c9e4b061c7764f238be2198a790c5150a593c7e0c081989e3b06f40eb4f1b83ae3c663ae87509d8f06ec0be8ec703c502867248198813f027c00380a09e2f1d9441f8f158f72109a789c6650d21378e19e8de29e2319b433885dc9e1f054476cc50f1db13c3636e86f09e170cf46ed4f098b3e20f437e4f07838e03940f64f05867a06da770c5610a1e3b823d6c7c30f593c0e41f883c9e031b6477fc59f07fe1bf277ec59f08121bf277dc4011db93b9e77387609df320f441f8ef78f72109277ac1c30dba3bce2d08187067a100c1df87b110661d9c0f14ef188de12b2777c83310613bb62d083f90386078a775c8350fd6148a774c7ef1dcf200c41c86f09dcb1fa441987d28fd7208c3f54ee3906220cc4204ee18a46066476fc7e910661d4276ec59f0db23b24418883310821bf276dc4190e1d3b6629187eb10461d7c0eb4ed78d4e1bc23b6c8030ed93b5619e8cf28ebb20cc3ae4ed380d60462768c3fd1c823b3e2128ecd8eca3b2e41f87b89d931b643784ec783ae3b163b2883f0eb53b0e0c58e3e9d83071c0f74211806a084275fc45b0a5d3af62b3819a8ef701ec3bd882b0e593aee30c86170ab1019e100861900cd3ae614885dc9d6f209c75ac8030ead3ace14683f29d631d643b84ead8bfe14ac3614eab8c223a723c2c64b01620b2414c45b7840a3ab22d7c5ff0d79083e02981f70f0a08c42d785b7041e3a9c755478583ee1dec3be882b105a1dc43c2820f0b623aaa757c05f0ab13ab609e837b1d013aae05582889d53183c2534459888e1162753c7830ee13a96102836f0d3a0d4a3e5c8010f953a8e7458770898b13142ca4ea188e6008222bc4470a3e115a609c20518253a7e052810501893a762f8863280cf019c11c4e9b8c8a198a74cc1cd0396008274bc40b07b11c6e38d8004864b04141924e9583960f72749c5fd0cc53a4622385eb0a3e11623cac4c10b291d6641587948e571cac3ac4e8f8b1e134a746c0630ab13a2e415877a9d1307fc02486030455201e30586328e4f0a1c31e878d0c9316f4393880689cb113c03184e50c2611da143c63d050d191e32386490b293a1e34e86bc8f371df441687848e431c843cd47318f061cc2742c44d0092180c232478390561e0a3cbc77d105a1e5a741c4b909a51cd640087348f93206c3e44e818d3a0d5273fc1ff0092180c114477590361dd273ec5e90062085273dc5690b4d39e641f87649cef17d43184e759ac20d846584e7380a2181c11840bb81761652738c69d1cdf17cc35d4e6d8da639ae2148e699042208c3de4a578c4a189c52b4e67904a399640987d69cc715bc28585a68c7318944d946378c7216fc31b4e618a2a15a42ac4c15848a08f460a4e5f89fa12d427442bb81620aec06c4e5d8c9e19d272dc6e90dce1772722ce4503ea12be0e38020895312bc2a384a88c9f193c32685949cb320cc3f441d583aa1fac411875e8fcb156438185948e1b156438685948e531ca43f24e57875605ac0d94e55851a0c9c1864e538a0211bc2764e5188de14042744e4f8dca1c42726c5050b49392e17e83de9c931d9441f874e9c8f1bf41edc76d1006211a0dbc1bd077d06b60db854b03590f661ed859307b139160c781c503e9390e2f986309c8316840dd8e369c7f07240f74e3d867a0e82255c5530a9202542554e3b867a0d9271cc5670d9d38de1fe8c57830e078a059c0af01661652609c13d06a52fce0fb8210804f304c016802717e5304e62b80251825) (q (ReplayFast.packedGroup 6 0x406636f86fca02f1a9c7e950158302066a809c6af105540462fc8662a01f12dc2ca46c38d863d042a38f93158e13cc8008ac88fcf402c3f341d58b3605440ea8f6ea01b05f40dd81e0a01739e40f04ec59d8a0782804cf030df53ffe3d28e3c8e53136c345872910291b0e28486c29f0f11a47c34ff1831e00827d6c59109dd3d2e7d686f09d8f20d4378412d81b604b264fc4b509cd1b0e7638e7b19fe327c56586af1a5a0e1c35fc6c30b861afa787c6af0b2e3b7e7c585229d8f39ec56589c902a2287a23ec5610a1e1abc2cb8e39103a207c3f98e5908fa148273ec58309b939ce0c781429caf1c8c2de4c158fea3f5a41fc59b1e1920ce2b381511ede3b7c0cb482d8092180c116482b8c4a1b52410c821018d208e25e859490431c74399481b88de129240cc039007a14ba409c05d0ab120262ce8ffe900b15b47f8472783f61c9a401c5a11d8d20062cc8f0e8eaf070c3ab47ff8b363d2a108c5ef0421179e2f384588ffb090c60a47fb848e39ca143c1fb050d1fe60fb8e7c8f8715b472b41e58b4207921a3c1fd068d08c60fc8230851307ec144428583f60a12145c1fb051511562238454842b07dc10a44dd8b3a1372291c50f0a45148628785208dfb167c37e41e98b4207a20f0c5a103c1079e2d081e68df7167c37d47018b3e1c02270c59d09c1136e2ce84da89bf167426f421383ee084a106c1f704191ed63e187b48fef200c3fb472590061c923a2c8030e891d8640187608fb3200c3ec471d90361c723a5c81b0e951cbe40d872e8f8f20b43e34773905a1dca3c8c8130f211d0e40987428f03204c3c045439046150a3fac82310411e8641187a08f9f20cc3e7479f90661e7a3c7c8330f1d1a5e41f86968f9b20fc3fa47af907e1eba3dbc7b70f9911b6400846c8e9b20243a6471b90561c6a39bc82b0e6d1a5e40c86968b7b20142de45878ffe161a3fbc7fd0b0d1fd63fc85868f9f1fec2c345438fea150a392c7f70a8511b63e7846c800b1c94002471f8e3e001238ec71d0009391e36f81c31c8d401e0c381e38b42078a296c56b0a5940160c581ee8dff167c37f4e378b4238da748c0331d213a061028e80845b07fc116422b83fe08aa232c44d08c91a9628c86a48287146c0a1422783fe089a114c1ff045108960ff82248473080411c45358a2a14d2297c5150a5d14ce28a853288ef113c23b429984060a621aac20506a90d5e102835686a708141a9434f840a0d3a1a8c20506a13e4e2b78f929e5b1b14796478584061e12726c56f1c99400e0c481aea00303cc72f4fff83c2160c26e4ffd896a134a7fdcf670d9d3fe62f986bb1fef172c3194ff586c235527f9c7b10ecd3fc60d881b502c601f2775c6b51dd53fbe2cd8f1c9fdb06ec79e4eeb8a1e166c7754feb8fde20e27f1c1bb03ad3e5e36c859b0de13bae37881591dd53b6e3728eda8ecb25643b289c91fc63e5c2b48aca9f2f3e5c2b78ac69f2f18ac7cb4fe38eca27244ac86271fc63e5c56585051cf53f8e4ac86270eca27245638f971596122e03c848a9f2f159c3578f6f010f021c36840e981ca03a40104f6f8ace166c7b747658ae22564313876507de3d044b38339064236c431b8f938a0a169a3b2c9590c4e1d9473d8f4112ce0ce41908ce90a0a18da3b2cf971f42297c0dd85a112b2189c565855f0da6061c40e883f0eca078406d8f4112ce0ce419080dd19d22b247c986369f87166c7e14f979fca27247a28acb0faf15a47f1475782fa3e5a245c5150ace18ac7f486d30a822094413881310061f5c3ab848b032a114c0a2852e9fd3159c03c862b1fcf3e7c0cd4fe58ae23f8e38c85a89fc312d47efc4fd099d3f7636c859b0d621b3c40f8831906620c43784fdb903e1b2a7ecc6271faf159c3694fd58b4205f40f14fd3828a3c9a7e8c82310421b4a3eac8230fa91d8e3e187629f9f06ec62b4f098da63c2440e479990361e6241ec83f107a2a4636f8a909e0b1b7c2028f049f9b034c0104fa381de07ca3a9cfa30ea53f2e1fe8e6c9f3f3e7c3ab4f958b323e527e4c46909193f1e3498fc59042208c4074ed98b323b627e1c1591db13f063d483a48e47001440087229f7f17c42ee4fbd839a3eee25c859498af16842048c569f7318ac3694fb7875e06b239fc75d0e7d1d5673287549f6b1b4c7d9c8211f47208c7d14fa58da619a47d288248fdf200c3f74fb18c6e34d27d7c5710b511d1e3e187468e833cfc3a047dd907e1f720cec03701b106560ce853d03293eb62c2857703ad3eae287855f02b21acc2cc85228a5b14542964ebf8a2a3afa7d4c62b0ac601dc23484f509193e9e18f842a9f4b1a44408c81310213e8e3de842a9f43106c7614f9f9006209c3694a998ac22a627cec6690d213e6e67082e903e13e6631386d29f2f1b747234f9582a2075a79bc5a11e6d14c628a85309ef73b24776c6cf1d9b3dec41843f987f205f42128ecd1dd93e4e3398e529f233bbc3dd4f8f8b36053c7a58f190331391e203859f1c8d3e360a786b11eff159c7bf4f8b810e1b3a7b7c50f02a23dba7c4c16d02ca00827c3c62509193e160de8f4a9f0712d42ca4f818b2213523f4c5970fd13dfe0cc8eb70d9d3df60ac85990d663b627bdc833103d3de63b0880310711fa636c850f0abe1abc3f44f778dba3dd635886f09c8f391c0f14f738ada06c27b8c50f1edf) (ReplayFast.packedGroup 6 0x40ec4208415152227ea86acf49221a0eb41d3910321aa26dc35f86b11a2e3d0c2a590e0a2071b447a4910d075a0e9c8818431086e1c5c35f86b11dbe27ec2048e02a20744341d386b122054356368910d1dbf05642cc855f0d623b7a71ec55f0ac627ca368d10d1e920eb44d386b30abe1b440bc8187132e3d0c4cf90d51352105638b84148da30eb47a4910d134e1acc2af86d113521b3c40e8e790f4a3c0c86e899f1c7a265c20681c903e2414c07e89a49c7b102477e83a50dfe1614117866503d2036c196840b061d1b464d386b30abe1b443128f9313451b4638b8415132e1b4440e87a51c7a44544cf4f49a21a1ac488383a7221a440c21887170ef2159c52881810d621b643679031103a282c3d28f0321ba414c51d8f491499441e8869121086e053c8838c9ca24710447d144158b5215242a584148e4b1c943695121a21a441c88ec14f1945432e2b390caa22310440f94f658b3a3d927c5c6af1f154436888910d074e1afc88e511f8ade142c2d6511d8d5e34fa88dc62515dd44663128d34a22f0f9c8745115881e1b9438785490b51444688883a7075a276c88685670da6209c75a8f9315da41cc4bc91138a1216aa888c3a72221443e36e86f2a0e7159c839510d875a0e9c218843708761c5c35f910d1462276c57a859b0ace1b648878adf080a2a446d5884110863bbc3fa86f30d0a1b4a887c3a70e2e1afc8868af5075a276c2b38431221e210c3fa86d3222318947c98aeca21f3d3c8298a711e922bc2886c55f0e2e10ec1d683a7221a165c35786d90d9e207440f8f031dde1bec376867b19dd44364ee8f4514653e2e7c58520a2171c5c69f5109867a100c6ed5107875a0e9c0b94e3d880638f2882c7f71071440e35f8d3ea203104c221506388d2418a774cee90a4543fe3ba87328f471e8c71d50d78d62435a87cd0f9220243fc6c45101853a0aa462d50ff8546317a87ccd4d21f2352287ec29d0556365a87dc2a51b6543e614f8c54a1ef011487ac601045902860be80a11fa9418e03a9062a1e7183c3068558a1d743ac68b50f18bfa0b5c11650ef830238f2876cfeb1d913fee35886d91ff61bf2875ccf506ba3312874c40b21cf0a341ef50e5851a0b6a871c33305c5438621b85a88f5b1eb44244f0f8abe3c3a86fc1811efd1e8e3f787a2a1bb101471e50db9ece2a4286cc83d105d435e7768f76a1ab3fec54850d1a1a2207c869c6af0abe1b3a868ceef0d5e20fa867c1bd0b360762866cc3b17ee043c63c50cb9e7e4052864c6d9080e20fc77186fc82ef3dbc36c86af1dd105ce0bb800b02e5431e35786f0a18b20fc724ceef0ecd20ce00480988fcf39247e741d582fa06ec0ea8f6f1066040c3f350c380820362860c0b700410016324806d000942fe36c8eea9d27192c74950bd8696177285dc4510b2942e630086baa16f13f451150b58d5e3ada859c55703e90946313832100e6094262bc84318ad18be316862f0bb942c63fa8e38a15f19142ee504188261c3a564c6e507b92b1e31386d48b0703742c184de957303740f04a1f865a10fa3dbc6b11c711de60c090408cdf1edc3bc466b8cde19ac2ee47658ac611a406e84e11fa21f82361c6c30eca2b2450f816b1572166c7c98ac7028a1ac42b186cf1e96207a856c4770ab12b2636187650ae23c9c73d852f1f262b1c27e8ac908d21a9c22984f10ac61894855c4872153399441286ca9efb1afc7124e47830e391a043c0870a412b2e36e87cc94bf0eac0da47658eca051456585971f262b1c2ae86af0c4a259e04385228ecb2b2c3618571143e1d944b38a5f031606c41d58ab907e61afc35a81591965259e7c98ac70d8615c42d384fd159211a42ae84f11e82259c0dd80dd1efa2ae41d581b102f241fc40447258e4a209a853c1871e9e150c421507ba0f60782415c5631055429623a80fb1cbd428e70e90a18be6390c84fc5cb0d7942760c381e08f6b0efc3da883aa137157c7be50998972135284bc76f1051425634d86bca12702b406c50918dca1c52847c46f09cd4236040818d035d422e3fa86ce9e971d747778f4aa11315242ab81aea10f07d4842c0f501f20082841c7f50d95420627081090d2141fe3fa90129ce30e44738839aa0fb062c0da507b8a82137283cc4030386401a83bc66909c2137c2a085838b06078283acf0320a540be33287149393016c13d46c393921b0c4b38f93205d41ce03a9014a0e3154c277506f9cce1232836c6650df541ae3518c12a0d3167c0c08725108e1bea833c4db15261bea832c8190501418e0be80dd032e418679f8808a0bf11a406e88090faa123282ec59702a61ad4291501ba036122282dc03d0131416605e84d49ec33d84793505780ea15942348625091a1f6c3959014a0ab015c04c50538db2412a828c099002605ba827c41d209b1b943874ee182a63b82825c6690df540a603a9028a09300fc06c504789b641162c086faa0870a541ef4f639cf23c0c62bcf6318ad410635981531efd40fe2b485a4a07b210481dceef107d40e62b38fdca06f1b642cd86af1dd23dba81ac6d90df540ce1eb8594a0633bf47b38e38a05f2b1c816c07520571594814c625204f3e7c80a5025839207d2811c01902dd408601b84d0a03f17cc721901d8b961aea772c48f1dca1482404c7690fc2202275bd0151d6e38e280dc5410335))) (q (q (ReplayFast.packedGroup 6 0x38f62b38e3c8423158482e41f783ee08422f3c02f0bcd1fa62cf87e8a38f062c7a151c58ad214ba87bc38f21ed470e36f83fb0df90d2e1a58f2ca38301742498476a37f17342e286329dd31ad477451bd90823bbc3764fdf889a11447ef51bb8ad23c828adc44d08a214242674e2d889a113c2e685c50ade142c25284a7012618ca715c44d0bae17142b6852f1e4205ac35e4d739fd615da6a3c6eb0b29067e0cf8558984b38ac6e0867b1c5930761338228981b189444247fd981a30943fe8d47049230726a8d15b1b250f461e88594984b30346128d51047e35ca400c26923611bde2b088008c9b182c32685dc8ddf0c6c8dd45778dde15dc37b51bb8cba1a3a7b0c4031ec1427606e909ca1b7159c86d86d2a3730e6c2fc83910d3a1aea8dbc6af155946d62018984a36719542ee47fb83f21fea758ceb1068d454e0209152a36317dc8d7c04104513a9e7539174a35b1a541a351ab84960aa44ac474b8e961e1a8d4c1c31fa9469e2fb826f232b00ec114426384c646528d2c3fd13fd1c062f68700a31f0a44147919d231e08e28d1c28f0041468630a8238a33f10144d440c5818a08528cec5cd046e00828cdc611047146663088632a31b06f47655189a31a462454251979d4e08528cac6112327016c11c51918c7a0a22882c7d51f913f9e0be8fe68e0300b410a46f58072026a1edc3db0e0119063208643220a1bd287fc23504f5031687f80c4a31f005c2ee518d8812101453a518b80a245fa8c4c40315f9461e0558288a30b18fc144518380a645fa001c347000619228c0c053046145fe3048230a2fb0fa41ef517b8cbe17728bcc0ad01fd45de02b80fea2eb00b410651739d4e0a225f9c02d17e5401e36e84030b3606ec80387670eba1ec477781d907820a9c37a51718ae23d028b7c571036145b634e83529baf35641ad8dd6a2d7127c2fa803d08c902d609d80b5004145a629689e8a2cf158c3129082a2cb317c6a682af1b6534c669b8ced0d0a34c28b1c625114545861ab83989a8311e43184c178c4e2aba607c627142d2a763128a9c981b303c1258245049e3032607cc0f049a090460b4c0f9a82303a8afcd6118e20aa46d8515d8c4e25628adcd5f054631ba8a5d15b2296316c1528c54a2970a9c8a5515b98e6358c1518d96a2b3002400c8170943f0e9c50f5157802a005c79251558076454e2fe822891af41e446148d591ae23528a8cdff0772365246bc33d11ad453e27e85a4a29b189470e48f3a05a23ca113c601044d452e1578d48a28f1b441d9514581ea0eca88dc0b32091437e04080209a83091c6a05095816644dc06c4fe3807e05d20eec5690b51074e0e9857903b93f4e02280490a5d3afe2e3800d0bb205bc35e8f2683231fd479f81908ad715ac2968ebf1d4b1a9c0a290de96df07e40fe83a289b715ec26d48dd840a080c1ec88dc8eab1dac3f187690b422dba0cdc5670c4a01d40cd8755091d2dbe06e84690a8615ec26e4b678ace066207ac3a70da215a42d4871701ea28cc3688e7b074e0eb407a84fd16de3e4c5b341918ace064471c4b6f9eae20747819053145d2d9e2b489d715d606042b3866920a63d9c42186a71e7e3f4a56dc1f30b22155427745ff8fea3d5a07ac3a7075a1b4473d85690b5210c438b8e8701ea17fc7c98adb1eae207478190531e822d8627e897695b73d044ba45ff93ba25ec0c085671cc6140c577911b15e611a42ce872516de2d9c5ba839d04c22d820c8d017033103d61d383ad0da215a474385a9087610c487080f50322338c8a38d0a8323274c2b390291f262b6a07ac3a7075a1b442b48e870b521c5c21890e120d60f6414180f50bfe0642743c56922861a7460991448bff159c75281450a5e3c9c2ff8e8721293a960c0859b03321d443ae878f1fc62974061831b1d4942562b381810b361a9c71c90df1d6e207440f81451cf21e3c777852f0bfe42541ee81b922963b24539514b9e7a078455f810902063a9632e82b2832327747f689ac81eb1b442b485a9087610c487083ad074e063c7a181c91d4a45240c881f107b20f7407a820305ea42542e285ff0c0217cc8a550e98bf21af2835c6d10ad216a421890e1075a0e9c8a681cb051a43a41ec906b0dce45148a1514d9d4a44328a5c0210a5e00e413e51498ad2450679091411e4d3a962b48ea49fa73f4c0cc4ea59d4a450a8a3ccf5073a0ee46668cd704c20bdc688867f1a29451635e85ff0a5d450e7938f21027a4506023816e9ec3159c83c81c30ed202843fa81451ec144fe3128d109ecf1b643678f670df544f627684eb0aaa16440fa513b8ad63afa89cc5c90c6144de01f80430a5d03a60c780e8a0d70f7c83583d8a26b08cc18340e981d212be0c781f303e2064425751339e4a1c4a073c0e701d6008203fc08900fe0082878c04121e13da63878f690e2144c62e183508e7307240f8447588aa1f1c39c40ed88ea03b4274512f88062b8286eca910f5a4372896ca91151d063e0e2818f03dd39ce0e28e72a25710340f85129831e3d0a893c6cf1d9a1bda892c6b11a2d1e8e3598fab02b21e8a890c6a71efd443614683d8a20f163c38851038cd21bfa86ac1cb06a540ee0a88c9c9fe31a8c1a94f4983223fc2779c1bb01411b46368910d075a3d2486a8edf13ca1ac47794f059e0a1ec44208a909de706f436e8ef3136e) (ReplayFast.packedGroup 6 0x346a949c67307914a4606181d89a5b34b480f8d269dd34a441fc8ed11cf613f428485691f26000c1ac929306463ba2949c56702fa168449f89410322189423487690e4a15fc71b52919cf613f428484f11f263b44947c9a5134649cc48f5285839a3a647c4846310324a12946c31908554a2e32e8576a5131b3c7ab86af14914a1e1f4910ca50b3f4c02552839d9e267a940c55f24a71abc8934f1787fa10920f1cf1703c5000e92980029ee3165c7b840038006470c7688a32a4ff18ac36652598e32444a8cec0d509ad3eee22d84a89cd7158c31284690a1e1c92721c6cd1a433b342bb4d1f9c7a16844d389a30b2e18940c38f8b08f61c9266cce6b0d99238e2cb8f0c8c0b035409a4003a386000c7678ed114510f2627e919d193d0a1e74c8fba8007238c35783fd0dca470c210841924b22dc47c986ad0d521a9c1db8e7b237649ec25d84c70b2a347c68583f307960f2414d8cd919ee07ec143863d0f0e1e343cc80030c0a187c3188d1c95d713f42d348e387fa470c20c8d2324961afc84f92211cf63e4c28484fd1c86347431288e315d642446908f250cee17e468f4c7f8ae2169a575caeb12ea0c8c06e8ce505e231fa93ec4bb1d32165275fc01d1d7d49ee23091ba8cab12dc14b8654a4f3158c632c3fd18c949de3de87f50d9949d61398636a4e703742b183fd030e1d540f351c387fa470a7d9d1bd063e3eca938d27109ee13e44f85271925613cc49651c38d6210943de87f524de470c2bc8f36a4df14f4367526d8bfe283a2d7c52f0b5e3c9a935cf7903b149a64088836a4cf14f48454e419c8217fc3b45265828a06ba7e1c6b31f852d9e78d8b66a4c7114c25452599da228c27e1c1bb1f850c7618e84289a37106468d4fcb8ac6496240bc5630c4a3f2a3a3c747102d305e3128c16a4c3189c3128aaaa4bf189c5514c8d842e0a02632c6cf10521f042124c2798ca309c0818c8ca4bb15bc28085a4a4a7061c77c51bd8c4e1b3285ac4011ebd3b4e35791bc9ca7394c77880db1da51eae19389be837f494c0df479d8c4a3f5a23ec47d21691d3e35f8d0688db15a479341bf9faa05f42b385a107fa1e5c77487ab0ed20e941d08e3703ce014c34a857f037e037408483471d7a409c3ce874f0c0e11b43f9525b842e0ed2110c22105b93a862278ea0a4831ac4920502f8c4a2b8a774c17d07fa1e5c3de84288e9b164c81740ed8a0603b238fc625161507060a98ee882b71b6436e8afc80ab01540df81c10e3e1d340ad52598c4a3f1a92bc5f10c6149560c38f36a45b1a9c91647978fea3cfc3d48fd71c722d9c75e83a1074a1a5409b87968ef71fec028877a8f2f0d1c3cb87fa9e771eec2c28f3aa4a70ff40be842524a3159c3dc87bd0f4a1fd479f83a11c720d7c0cc4fc58d9a3f14345524f8b8e176435e524d8082482a84fc5bf213d1ed63da8f0ca49717142eb86bca4933aec11c52478b9a175c36491dc9a8f175c2e984511a8d49162e285cd0c61490e8798630a4831abc57a49c1938201dc497523f8dbe101c784523d870648ee022822a9fcf189c0398fe6a473128431b422d808a08b291bc13d06a948d631b8d009ab3369c6ac82a918d548c60ff820305b518be140862f2461425e71c909720f148ce10b82daa4630a0413c86111c85445638b9114a3ff1c5c8ff522f80e6189c81352238e2e488a916c33b07252a763138a9ca4572ad41908994a45304f41ee4f718abe3dc2913c5fd045548962f9909f0c65488e19b9100a44317042e886bca43f037426e51b5881246d290ec057012d46f636c91bca3f71c5c8fd521b8b82174435d4dfb9b4e37dc33f8dfaa4330c6c6d3521782fa2ae28ded1bd1ebd485634e91f4a42717e42fd8534a4230ca421e4acb8b422b2a116c5fd0459483e0c38f7ea41b0a4c1ef520b8c0208aa858d0b1106948262fc86ba98af1da462b52078fea1ea471c83a10d4e0cec1ca4e0588263812902c28d0611480e05b830e81f703ec0105201881e393a7b1cf63105d27264e48280a3e747cc41749c9939202628ffc40f088147f62039018a3f7104c22051f9881e41328fbce9d0ff947d630086bca3e73c0c7af51f18dca02ec1ef51ef8c56123a8f6c1ff072147ae10e839aa3d320640d751e79d9a1b324afc6250c4e257a8f2c3ff07ee29f28e1c4251e6e1eec2c28eef1ee93bc62b785011de13f1e7e386d28e831d0408d4ef7863e0c644ac46fd88023bdc73c8f030df90c5e18b842a9fab0ff40be8eb71c7220744148e790f823f5277cc4011e6e161477c47ab82fa1eac3d28eb50eda1ee475e8fd583ce042421446fd88021bf42c28fd4884f0fec21391c29fcf159c7f351e39d9a1bb28f0c6b10d5e2b9a8efc2990b8208b28eec44f0a2e1562065c0cb01a20082801c56d02c6400a043c55f010d476e1a481438312050a034c18d00d1476602b80370135475e2b981af036202541d751d590821ec41df51d3914e22ac0104c0f8c4a303a565c1c3159529e63348a78a3a3105c39c51cf8632108a8e6c6c506a53b763578edca39715bc28085a6a39307cc2a585a6a33b151c2d344ed81e619cc27644e98a06169c2a3854b09d216440f650fb8b9e080410185d50cea0c2275bc5671d6d2b1e2b38ac6a04f159c813505d8402467280ac29d21f51a5e2b390148a27144c34b446d889211b274ec60b1d39)) (q (ReplayFast.packedGroup 6 0x4c6e21b8cf08ff30d843fc5319854a1fe2057c0d9015e07b298bccc519c608f4666478d820e31223bfc6990d420e62118c13702b900c62f683610062084a000c77f0f1a08c40008288a27b107433980fd227916962b785a494a7159452940838ae63a840108083094d3d1e2088f46a62b0dec60953138276073a8a2c40b2289259e2af89668c0b024419b86049daf3b5c236531199fa33541dc8cf2a61f20fc41a930d8fea434a985c1b50362015c01c80b4a61300ec2fb822aa60f146c28a8174a223062c88851e98ada05a48f4523b95261382069c0d302691fee1c7923a8bc3178422a87faa2cb3e242364c55a2ca3152982c53d0a821232901d2030531392e0e486e51c963ca2298c56d0a614c0e41d86f0a603194c14c52ff8fba3c0c26f52fd8b361d747778fef25f23c3297dc75b105e3fbc41f92f9828a4a9a97bc56d0b5d4bc638b81dca3bf0dc415f83c725e20d5400c91dea4170e1490552f584962fca6a5cd4b1aae09146a15165a5ea45941548c72a5eb0abc1558c5e98ab358c62a9164a28b0ca41f3843c90371f7473c92bc89f713ec40d5045827605ba274d1450761137e82284de81e303c427452f3831607ca3e3c00b000e0d4c2e5823888ab1df43e38454a5e3002c00483c7057e0a642e883548353017c031855903520ec2684cd0919c24bbe21c8cfaa5db0ff40c381bb03c54bae3e08f2aa3cb157477550b9a1720e522c1c7dd1cf2160a8a3d147076147661fe91e4a31f04748ec476589ea1d927e8c5631fa1429e100918ea10313dc84046418c7a190284ac5152129066e27c819aa0ff157483f475589ea1d522cfc59f214d3b962ae8ee4a5134a242685071a0e21c4a974cf0323f94b9e33992e588324242418c8310f753bfe36c8efea5c70b7c91382da98ab0ab462a52e18d6a4a2a96fc96100ea2aba96ec6a725154b6e228844d09a9322e36c86f2988331040878c8aa5b3146c28c8352a3d70e9c8f54e7d8cca423a0f3c7dd1cf203740f381e50a8239f296bc3fd085142ee28b90baa17342e41c852d58c4a1a2a969c5c50bae1b028f6c20523d913fe07984ff25a312d427552cf8a3614641ab52cd8dba4b2e32e86f280d308cc034507b8fba39e42c2858120f54b26231852ea0ef037483b52c7813e18dc3fe40fb828a448207bc0f701f5160e06e8582a58b1aa43568e568b07160c2a084e0a5871974960c31b0d254afe339908f896a13ec8474f558bba396c7aa52bd81ba41ea7f9c32f1fe51bf61d586fc9ea315440c68f50a57739944128e36a0873a648218020a57319a45204c578c4a315a7cfc1510a450076006801d02dd315e60a8c569533159c3138f9f15314ade0c88c56a56b100c57d52b3854a335a958c56d211a14bc2318020a55f0abc675497f82c225fa932c17924c94ab619592ab851a0c1a872c32b21c94aa67b68f26a54f1a9c23652a5828a028267fc68119fd4a8e10f82daa543090c8c5529f876233ea94ec627063e1a4294dca3302a62942942c20504060f62302c5070c0934b6243847b9cce3d5a043d171250a000c7c989e90c4a142494d855f0d5e165c28e850f0b42061c3658087103a1fcc23d8d2ca53745c494d508b8d62422a94dd28500063d644f652999cca3f22690cd210d954a5e186806180c208e294ad00300414a4e2fd85f91e414a3e0358fc8a50b000c0be92851e8215a488987190a8e14247c985a1152a4a3c2768b10a51f2c3431284f308d22dcc94152898bf6198a942c0031e82444c7c985090a8e15a438c92850d5e28fc3128d2d09e613b452052859e8215a452152838ace1c9293cc217051a0fa416e52738b92198a8edd083108542d632e8e1ea053171c3314ff381ce04aa7eac5d50cc53ee623184d08383165c0e04f9d88b61342757c0631d5d3bee7f983c09dd3157c2cb86af0d9e3b347864e378ac63ee268fc6251345346e33283c898cb04140ec497f8396476a37ec08d02ce06b22d9c6a70c3a1b320dfc5970d5e3c3202ac5e30429000e76781bf0ae2169c27e84f11f26000c7689171147224ec9398a36800706fc0c9800306b216cc76886af0b2e157c28785a107fa061c3678f8b1e1e207422380331cf21e943f98e3703ce2dbc02a4287850e00822d9c1bf0ae216cc7688f9322e229242d3894309e213f49398a4c8b67000c0df85710842145473d81dd02d6141438c8e2b238a1b9426484bb0b2a3b440b58f270d4e16cc0d8818d250a49e445045b387560e042d946d588324a1a2d9c637181e34421a3c3470b6608520dfc1bf0dfa11f60df90b5108a204423e84210df21f5c7c989f30e32444c2d58625125e13c427e83231f3a27da23ec5970d5e3bea0dfcf93084206fc3eb8719222616ac27884fd1c7a11f40be86d5152a3f5236acb192052265223ec9f5126249cc4fc41bf9f2616847748e3d18ca1b5468d817d07f2347c23e81bf12fd347e7c98b012052260a36acc651da23e4c7748e3d0a12346c0be83f91476165c35786d5146d346e6328ed1250531967688f931dd238f468d8c651a3e3f56357817d0b423f5423e893e9a3f2924814894298cb3e4c2848d1f0d5e319236ac625010e1b544138eb51d7a12046964d1f82fa292431283fd2512409c40e882900d639e43e081e70852036c18981329a37346c9498f9324e24a3a68dcf930a12269c28783fd1a3e) (ReplayFast.packedGroup 6 0x137c0f24abb9e9a1b0c5108191000629847d08ac1157620ec3e09171137625a27a6c19114423d345308415238e2b4456090d91577166c41f8f770d4e1abc55d8531159d3d360c8934915a2392e38b8fae83233e4c7258a610322000c3614e4b9f2606449a586c312d20c8c9a68e4b1e9a2b02725c1c91c7e1b9420d855703e21c5472582fd05e20f8c670836907614d360c886c31f264d2c4b48ad10646109c56091d101b603f41ff8acd085213dc33492ff0f714d2e7c98f59159e272c7a28a2083ab03f48e841919f26272c510934b12d2064453081bb03aa2b3c9788f3d15a10646510841515a2064481b8ace832310545688e7b0322414c27e8acc832315a451088431e064bec5608f4302f206429a5ca212696298420a80f115a22b3482988411cb23dbc7ac8acea69728849a48ad1222a4bc4560918d159d4d267f68a208aff1d542a1857f1571418606e84f508d205f48308a52a0bf13d482f50f59fa643d29a3c56500ea417a9a2c62514c14c560dd86f69e331a7498a41979e32065a828c03920a14d0e6bd824b1ad94d062b6818b222247a49239084a67f006c00f81cf21753c2e1fb8f0a9f1f06ec0be8f8ea67b0774368533b8356492299cc3b706ad17862b68f2088af120c01485e0806700cc22b4f5384ba3d4a8d6c13723594ace9598d12983b00ec60e533799ae0a8c66253358d6224e2623d335188e0a74622533585520a7c65f5333989a0a7c66b525188f202623cbd2510f2d4cc679f932f8ace3c7a996c425264b1ef479f8f1ea6171ef43ea8f3f260b4c14529525183024942355c7c11375144e37e802086831aac1a08512a2fb39a4367476f830206423b5c32705b5137e3b788490ed61f8c06e866909bd19be1d4917c83ef19bc0fb400580e2001296fcf490ab14b5623484f509c12b765488adca59719ec3428bdc8e3b1c7439d80e0a55703bc0749137103204aa883c1c90b2940ce1ea90329f3f16647cf4ec78fd61614763448988a61222838d10720e149ce05f871b0f8a1162933c3eb242148ee0a281d2a45b3de47cb521f9ef2076a906c08d036547fe1ec83df039645b28eac6730e2145f61f291fea2e703bc8e84dfd8d7e37f287ec18b25bd1fee30087faa02b0724372841b07bd009e014802689df107407e87150b1e164c277855503e93b762cb8edca01f43e416d86c29f4b13dc7d248698c7a21a405391729fff1afc68b40c98c7a029c064873105113fd6102820307c53fae2ce81870d9e20743ee87f30af6487a2bac67b0aed07a60c384030ac603740e1875503d113763e887d30fba3bbc26e85751eed1ece36e86b1067a0efc2bc8f7521ae20bc29e8ffe877f0efc3d392670f653bde77b86c3062a0c6c4ae4f519892040c6004e05831a204a669ccd31981031615785e90189374e2df927299a7334c1518c489ac7486c8084495892a017423b4ca38d5e1ac45384bf383123d424cac99521fa40546c449959a9a358c1508d4893271abc41f898f9fd63dc24c5c1c703d925864b08caa92f337bc1af8caa92db35541ae8dd492c33fd46f7495580423a64906458389ee160a4a1c261233521a62f482af17e5219e334923b20a51a36346897910ce262c39486b110d21afc6fe8e250da210d41f389611ba60c544b6492f82e6328a346c72910ce262c20588690e521a344aa81c903de152c2d4468d90ce262c434872907ca110436889610886189c194896d0626250c49788690e52219c4c5865d1fae20744128f0310223d3c34689950cca48024a1c72910ce262c1f2886907521104433898b08161ca2434c94310ce262c3948869238e255438b89951e9e211c3b688430f52210477786d90812061c0dd81e901b6260c4b683a5045e102c19492aa9307166c9654869925e21a4312930a90d3219c4c58717132a1b642b387290da63c2440e84091e06255482981c91e8e264a3d8c2e908791ca639487b110861fd4369856326151ca6394862712c11ec64c789951522260a394c8690e52085c433898b0da2263c4ca83eb1306101454888410f623bbc4a181b7245a20fa4c7c867131621a439483eb0e2e260c20a89550806219c702898a8e5325b48078f93131e219c4c586250cba260c38b85ab0b5213c427e8549132611a420987130cca4b54394880d0aea3bbc966500f932a250c2cd89830dba4b344178f030df6414c33283c9132521a64bc898310ce262c8078955128606f420a89950dbe1014434500f93063bd44bc4869867a475454841b78dba06da433c86712aa3b444a1486790d2219c9968f57131e15bc997917d0f7a3cfc99289830392106c3728ec3125e159c71c8fd71eba1a5c353861d12f201ac1a58505095212b422e854d08e2403c2ee532f9dfe2652996c81d10523c0c3e0917d1e0226528bec943264a260c0e4841b0dca3b0c4978181251a3e344b68979051a45f2995c4fd25a14ca635f83ed22494b7e2b892df25e54c969929327a5d620a2992cf5726173e4c4c752dfa61607ba3dac6dd067a1ed2859d0b30e293ac6391878a8b73033c06b80208533102c14c45b18b6216e47588214a367145c28c85890b1646ca4e0c9c125be01e4039898e938327044f951878c7a461a991c54b00c94c861ad835f19954c7e68583b919ad0d1e3c387750f320d1a3e3c7c704550196033823900ca156298ec40b250d)))) (q (q (ReplayFast.packedGroup 6 0x22e60c5857123ba175c2e684150d911fce0c087f2871f3c841c7852e916b492c0b785348f630f94226852f06f60e1c3d883d88a671134007801f02de492c29948b1923a22bc7a2888c91233ca42ab8e3e90eb491488c4865889a003c00f8865238a46ec7158d1c90cb22c445a88c311223d1443a86af0abe1b3c41487c113762192458c44d1a76230c8dd91c50bae171435e837b070e129445883e51122166c104843f1172232221fc40f0e2e3b9c1ec82eb087d22e671588750ace11348dd86a708a21b64829884110863bbc3fa86ed0d96195c31284cf0a0a22e269dc2091a76401c7d14d3b8a3a175c2e286bb0d5e174c2e690070cea34ea803c51d0bae171435d86af22153e8e33488c89dcf1c5c9004e2fa4d2322a560d15b21022b020f2c1bb03c90f6e20483db1f9d1d4e3a98f1e997718a47e44ac1889a114428484d091af072489548898dbe412a252c4a50412003c00f801b002e32ec71788890ace235c8e992f1089a46ec3538569115e414c42187f50b4e1b2c282916291af082465d844d08a2166c8038ee711ae1d9c3ae8fa31582433a46bc4a5082a235a803c6dd037a1134773891d20a6401c4204e2f9c56392c48e866920a6210c42287d50fc620448b88f930d1a246448a4889889a2224773887099771294104800f0bae007c2e2851d217205c436e86af0d7638bc438883f105e3c0c825888d0e2e39349228cba9c5f14742eb85c50d761abc85c84a50412174c2e6918d18721c5c85d4c3990e2003c00b8e4d248a228c8b184f31c5e142461c884ea17342e425250bb8cea22bc3348d3aa1731abc28e85d70b8a1aec2b883b70ba6442c375924703164cfa840c0d50cc5401e2cd844d08a21d7477781d915821bca7edcee30de53e8e777910e994333e46508d331f461b446834fa3801e1714115932115393bce136923c9c6b0c8c21447298d5e246a252c7291c5a1292455c18b1155129677484a491c73bb4471496da2fa10aa252c72912da082471a84a5109d38d6394896d041238d434684a5864613dc2b7844d001e1144227801b0a0a134425284a7099e03648df827505b236ba71ac7291c6a34f40a2913a9dcf47148dd8e41828a1a9c69e4e358d4e14b269ec59b1fde1d8c41d8f0c915710747d1472992da1134007801f1a7a1ca445591c5237634760b78c0d870e0e3467d48aba48a175c2e286bb1156347460688891c531abc6994d1d9a3a18947a289149a3b0fe47a288c3083a0fdc68e48aba2c622ac35791e711c537660c092829977113460688891c6a32ec28f8e288e5338ac3948ee912291ca61db800f003e006c00b85630c4a37648e98e410da6230c41487c1083a26ec97980ef0e51376636e86af1b9f165c48d4d3d92da174c2e68675248a0edc10487191a7a245c3128e1d07de444c43683231b9e0b4c16892da9873026403a8c389b4301dc6034d77a1961ef24b6c96d113e38ac86889109aa7062c2b892469a8f471487b91ba92db220c44f86dd089a06f42cd8ecb122247148dd81450d4e3b9c7f7491b8de23bbc7ed491989ee158c3128469210124260e1921691ef25b46f748bb88224012452d171109d1cc636e859b219e3fbc379802b014e031c3989190910f165c6454865a2e2215a104c8a5117623dc4328887041224249ab88e58ace4c9479548bb923222ec472891b15771b94337491990ca221c2b38209121222941fe93571de523961048eff121107062b081c090cb229447288bb0412242404392ed06462192472c5710316491c472818b1c7e23dc7158ee9123123961048909114a3b4445d48d98ada14ba337c1c921750d560a2932e84132294104888726ae11340c08355224246ea1aac209110e060454a8918841308248e388bb03760d543378f3d12350d5671585d70b8a1aec48c86af0ae2003c00f88e502ea056465690e11965082647b820911ca22942cd8abb1176100c6a3888711b205140b5835491b323dc4528abb1176166c2018d47110e082447283a9003e175c1ab844d238a42e448c83eb0d5e401c46c4d47a6ae200a55dc8a50412239447b8abb110e0ea40c58f731232264c0a2916e957723dc452820911ca113428b8f45123210542b491c52376246c6a39247071a0e1c20281eb1bc923462b68aba86ab264c48c4209841224641ac924b089a46ea104c01f0bae0d641aa88f7001e17342e280170a3a1acc969833d1bb21b444688239045635dc6a9823d0412368419488d8a61309bc98452b3a56633129abc44d028a05448e28918a6ab1abc98a5353a26e424a7c7c5671f1d4d1e0be9346a6a317e42ee534f84d6482a809c56f0edd15762ae9012a10342047e44bed820a2fb29a6c3a91ee540f67af86af20793dce0b58f729a7b19a469e534b829e326a898d13104554d2660882431a894cae20292b6a01319a480447ad880a1eb454852b7a2e62872881c6251e113c5633280db26551e5e3cb87bc959b158c56686d288030c8c1ff84011e2943be3688958902f0c8c40b50d98eaa41e2750c4ad0952117c7505047a05a06427a6c46909e619a48234ad185fa139a566ce6913751eb63d690ee9583195c82c4abb82d614ca530c32325d925a60be92b6884f1fd471b44019e06440a0c8cf9315762b447a686c3144206442b891710b4e25a427884fd06462b342138ac11e6629840dd840101ba) (q (ReplayFast.packedGroup 6 0x197c73f41d180560a7c0538359177a46143c3877503a22e0a144c02b041e0a7c053835917660dc45de85df230a1e1c3ba82151705083e14f80a7175e2eb48c287870eea2eac1ac837d07022dfc0e88bb083f7013414f80a706b22d345ac8b4f230a0dac1b7878716922d6c3ba870083a317b410a404d853e029c1ac8347077216c4016804d16a22d4c0e8838116b617b410a87710f0646145ac8301169608f41078305166907465a7804d8b6200b414f80a703f60d6409b81d1230a1e1c3c58775041a085411d824b047a16d42f68723009a0eec1448b9523362ee2144c38105110eee5cb919b178d0a265ef8943174507462d883470b762dec1dc81d105122ed41828b3c85132db45b8842d060a24745a341d1805a0a7c1ac81d10476092c11e8b9d172a2e5c31f8ba30bda08543b8878311a23a745cf41d1805a0eec1de829f014e0d642869175041e1dc43bb8773163a1e0c39a879305123a7c192864303a2161a2ddc5b1005a0d1c1dc83bb077a0a7c05383590a1a08042dd8bb517aa2c7c5e1838117ae17b410a87710eee1dcc3c187350f261e244688e9f05122f4c0e8891717b62f422ddc5b1068e0c0409b802d07760ef414f80a703f60d642868b21177a2f2c1c08be50bda08543b887770ee61e0c39a879305fe2d0c74f81d1051216ec38d804d12862f745edc24b053e190c1928587a5d6161a594c735018d1e6621783ee8f132d041818bd48b6316c45af4721848a2e2a2d8cb6b06fa2db21a3c29f014e0d1c2d88789169e2ecc1c58721177d1e261be838516a21c845e645b197062e145a48381050a2e443c3879906bd0d1e14f80a706b2081c016828b026e1e245a7428b8b620d1c1454789853e029c1ac8b5116920e040168b5b0bda08543c4877095932ca41be8b2a8f131e0c142472186be1c843c4828487a7146428a8e6e85ab02f4229858909a901be22980bd0b1213545b1829f1592029c0ff891700de08ec12c8b29177a0f4c5ca406f83fe245c5b18ac900de2ecc1c48b4e80df0a7c0178447014e14542a88545028a147c0d98bb306e20b544e7895903f62ca45d58bbd00de04dc75891848c6b11e431a4ac99766469c22980bd0b120b5426a463f870218fa560c7770f963a4255ec479013d245e30589168c7f146428a863e95271abc55e491d8e161c6248bc5190a2e17c4857479b9b66317c1538d888d830aa41568b8c8c7f17cc36043d38c7e462c3cd828887a30f4c1e84171827a05c248acc4719a523fe0e48ac8822f0c6c08b48f58aae4c8a062c02d0189226e2cb889a80d3020403448f185524bd222cc5ef08b12346150918691930b0c74948b988624cf21afc35f2359009e03580268bd715847cf40338bd600ca458c03b269d20061668800914b0b5c8a948a39fbe03ea44fc181240d226e2af8f8a910b07348f84459806a116243dc6fb15264b5243ad0c520f121c60dd929090cb00dc849486384da482a427c2ab055a3112410c821183235b41278d7a9043208412182451855208661082471b491ec641087b11a9520869a18d428f6308f41208da48e0734c42e6c5cd0cf619fc69745cd99d619dc674408f8ae6023c0d744ef86b633ca26fc47908ed12962e18ff688a30c9c93c443f8ce613ba1bdc41d0ce603f483884ef0e0642ca0aec2890e9605720fac6730316107407e84ef03ea154c7d642098a12472206fc0a501be208207dc0fb08a20dec104844d087e220c25291c523760514353920e894b220c9aa8910887f03ec76884508413082407d845106f6077c2eb801b0b8a005c71586bb010e03fc768891110c21abc06e8c8287b71a9c35788d10d190dee1ed844d0bae17142e6837b08160cc4252437b8bae17142e686bd089a1aec8e2837b028a0e1c1ed83e51c561a9c21f8e7b08a203ec0dd820909e2141426f886310da158c31290830fc1137e26f8917111a15062b187b089bf037443384df0a822ae22e6cf93089a46ec07d845103760f6c2e68f3d222a24722e6c44d2376003c2eb801f0d5e17340ba8353248a32822e6c3db07ca345a270c5d30b8a2b02252c6bb0d7a47141f283870879114622883db01f6082425288a51f26445406e8d1c894b114407d82090ba617344388c390ace05f438b88af0cea1b6482584a5108a211c71687e30eda213c27b84e08f6313d48314451913e03ec1ed84510a2e3bfc45786e5030e0ff479b81b90b29045e061811689c341dc42744a5a48a16748b188af114619a423487e117b6150a1edc4a509c203ec10488ff0db219a41ed889a89c3138438b84a501f623c4768889a89c31294726887511e903ee25280fb1172226c43d844d1e8a23ec2b491c52376303429940fb8412219445c88c90a96072445880fb082a103489580db0f623e4c68e8915111a13844424d1d915e228c270c66909c1245648a886d205a245a48ac66909c240dc48a49038d5e3d9a3d8c44d23761ec429940fb916203ec45c8883113e21847a2902d122215ac48148b1a2e6219207dc8b1117223240bc80fa957747141c391ba91632aec43240fb81f63bfc44640fb889a3bfc45891c501f646ea270c469206a21143f184f309c1232679a8864917321947998865031612942b891dd117223c46a98e2b11f63c3c8698145105242243e08571031647747d785a70e124bcc4dd812110b91f863f088431e99) (ReplayFast.packedGroup 6 0x13c38e406f8e0a346202ac24d1a89014e19e8dd4805b00b40298b790cf62dea016c06f041e014c0168b630b16153c063871500aa0f9438c405580a600b45b181d103f60154107806f018e0b1c4ac864b04060c4c28c85170a36480c11a85dd06ae17e41cb843707dd031e16383c50f3101be0e8802d16c6031c037820d0a321454904839880df00b45b1805503a207ec029854f0b161c5403780e10b7e146428d81f907320d5c11a828d12b101be03780530a9a153c30d80e1818e00b45b1864b0406145c28c85dd0bf2083c07091eb0e3103860168b63017a01540e881fb062603844ac406f80de0852106c5190a36083210acf930c6d08361e7835683f3146428a86ba80df031c2f885190a2a1aec0168b63018e01bc308835900aa074412c81fb03f208343b88e8b00a60e6c13b8bcb16564a845cb420f979e01540e8825903f607e40168b63041e2d74163864b06b208343bb87cb20222fa433185fb1d222f62107c05317ce19ec5f141f983a2014c5c781f903a20854029820e842b0744016828916c507ee0e8802d16c60a6c3608285055207440298b8f03f319fc5c541d183a200b45b1837d03f223245dd41f983f2014c96541f9817a162410a81fb09a9074610a80c780a62f2433d8bca80ab00b45b1823b018e090c0fc80550586074202ac1f9018e08f40168b6300aa0a265c282c7050907e6063823d00a6083c0638245048607e4029802d16c602f4564828916a22ecc5e48bcb178e0dac1c2863b0c1207ec5d68bcd178a1a542f2851f088e16f43e585e685130afc1be91a717710a162f8864b0cc507468aa8ac8818f031c0e88b9f00a619ec5d041d183a2085601688c916c50746063851516fa0aa41258249172a2e74593916b17360d645be8b4b005617bc10a87770f963a445d18381172d031e029802d16c6031c0e8861100de0a141248263166219ec59742858c2201bc107cb8f0cf62e32037c2030a32145c03741d1818e2d7c1258b7681c3146428d828d01c2458209bca27081227fa070c2030a32145c148935105c5031e11d80e1232600b45b180e103a208ec0638b2b057e39fc16a8b2c818f083c0168b6301c20744063823b049e04dc15f837d1cfe0b545db4137805602f45e48bcd17662f1c1b582f503f62eb459f8bc503fa04dc052804f088e147c38d87c50bcd083e1c58385176507ee2c485151d0a126426941d18406146428b864b0bfa1772070c61101c2093c5dc837d178d038656485bf047600b45b182030a2e146c01d805b234608a2063c359005a2d8c0638b4f06fa2d42063c51504b22d24154824b04922d5c59182f522d62cd45aa80a5020a17bc107821480df192c7df4053805a2d8c1448053169201bc11e80e080df0a2412c805316920aa40378b3506b208343bb8735018d038617b8b4a80df00b417e8b6280a700b45b182fd00a5015611e872080a70a2412c802d16c60d6402a806f00a62d7c14d8359047a08343bb8735018e2cfc1b48b3b073a0d1a063c0a5020a031a029c29b17062cf45d9823d014a041402982c7041a2eec3b88773018a1cdc3c980e11da20c92037c05505360a2412c802d16c60a14163806f07020bdc5be8ba316722e7c0528105041e1fe202ac28904b200b45b18055050a0d64037836907020bdc5d18b9316fa0aa45d285ed086e085436187710eb20d7c1fb81d080df0bdc5ca4055851209640168b63062608bc0fd8b8317660aa4037805507a60e5a0fdc203017a162428a81fb047a090c1228b8b164a245c8b584d483f7194410183590a2a07ec1828b8506e22cfa182c0bd06b2162428c85170a2a0c141b88b8b0c16245c2ee85f509a90dc60298105014a0aa410689590ee21ddc36887370e6a1b0c0708ed11d3d0c161c0836906b2145459b8b3b168a0aa410689590ee22d1c3688759123a1b0c1af83f7168107ee1ac85150c0e0c141b4838103f62cdc59d8b45055208348d587710da21d64361835f07ee0d1e17d8b4083f707ec30391810efa1dcc4788b7f073a0bec5c34305970a2cfc154820d1d464602144c02d16c60bec144837d06d600b45b182f7175a2f0c1ce8b96851300b45b1851905122ed45d991df05ee2eac1ce8b94851300b417d8b62850b0bdc5cb41d185f62e62037c3c7259d015613d87b112b101363229010805b0134016805506e20da45c14055809a00b45d9836b170900b6026806f05120a145a8802d040e081414f80a7050602f41ac851517660dbc02a891703a2031c3998775263208542f68be083a30c4c191832121de403a02ac36f053e00b405383590a32146c0e88055042a17b45ef4285850a0132144c207009a0a0c18980bd05b60a161b48b6a84b300b40158b48841f2ca43bb41fb8bc6177c5c8404d809a2da2037c04d00de07ec1b88b6883f701345d6806f06d62eca037c06f009a0d6410781fb170a01bc1ac804d041e07ec12c823d172d09661ac829f014e146428d917503a307443b8420f853e029c5d78b9316fe461411e8ea683f70d641b48b83053e00b40fd8771041a08f45ca41fb853e029c28c851b03a31e0c99c828480df07ec026829f014e0d64015820f00de0dac1b7836917962e145e691850bda465a037c04d0056083c0378bb306ea2efa037c04d0056083c10082830a32145c14481d106e22f1c30882590bee01bc8d985dd178a))) (q (q (ReplayFast.packedGroup 6 0x1a3403a84f9180e349c82a916b204111ee279847b0ea11dde09c816e8eeb3f443f04771a53220923accfd320c91d5636c8fdb1df915ee833857b20d11d462b28079197511662b8818b035d07de0fb84588e6f080c1028e968e6b4714264903e8e670d4c1a792d90d46441a192c6b11525054e192815313411c8e6b38db7055231d2390c8a5074e43c238ec5470a92186a14fc29f1b291c4e24182d48e0b331414eccd7053a338a380c3491d291b8e0588298834f1e6c0d386e3053e31ca371cd97034f0ab41508c5a833f069c983819e82eb004c00381748d830c6c68446bd8cba340a359d085095d19c632e86950ce233aa34ac65d19b919c614e8cc88ca319444278cc905523142328ccc1255e3122057c03710ca02ba324c0fd01f5190e202840914d118fe0ac814f13f505060a081ce8c77006400580d88c13070c77d9078844b00ec11245ed80b239822f3c313022a042462045e58b7e40721c2cd39087233aa113c385044d177e2fb86328b7b19c436392e48b7713f42d545b582d606b22d8c6e10d321c521aac3551085003e87e8571002e003c07d907d0b4e140404d458787b23fc41ef452b90721d840e9451786b20ea407a809e8a1b1c642d544998c0e395a248c59b16cd111e37283e286ab3cfc1aa889e888b19e43408cea82e305cc0b8839288830eac906442d8b363d2a1cbc5650faa3cfc80d4347883623fa19fc33f021a04545fb433f9802042c63c4305821e313a16ac247004b00943bd406f8bee09a431940538d723c9a00fc62506a100760378415003a0cfc0298305037a166c1a386e1041a0e5a00ec01d067e007c4ed86af060a1afc03784130e2e105471384031359007e029830500de0cfc00e8173003e104c37281510e2e393457686251f6203d416a43718dc21b8c7889132803f007c4c989da803f104c38b8415231a32e42018a70803b15a402983050dc2163c2d78145003a1a9c35e85f90a5641640f7401d8dc20cfc00f801d00de104c3718f2108c23c9478887170e25007619f830500a61b8400e837110ee463410688e686e30c14037833f085a0c14037833f003a014c20982030b8e0814370814f0d7a1ac41b8442d882a3bd443943cf837a166c935883e878f4c7c67a43c58402080c18443bd9fde4cc43af401f803e003c22688b487771d5455c43979dea1afc8a386b1072e1e8c4db4397829e32b21b8ccb7194a0ee46544351a3ce20fa19fce4b00dd015602a8c1a864b05640a789ec81c30024811406f8dca0fb40298305037a01bc2c983250e0a0cfc1a8835f0ada03843b3900520f229aa1afd1e11ffd0d46382859b0dc21b942c990050d623ddc76f88390ec23fbc0a292f70d7e2a0c95a8e02867f0cfc029830500de1b842cd8f771dbe20e43b08f851fde27b40a2820c867f014c18281bd00de1b8419f43259f5e0c921a3c14503ae1d8c41d8f76864b014c18281bd00de1b84192833f93aa3b2c5738569041a03840a28751265d0c9672686e500de014c18281bd07da0c943ff875f0fea1eda192c9e90d6218948518e24860b014c2cd806f0dc21b9436b830515b21ac43788839106a1d843f787f51f562bec1928a750ad21b942c985a90e0a401471c89de864b2b642cd8f8f03760c944ef4305860a1b9402987171c9607744e981730d7e2b7c357815119790c160298e4b06090c967b692f6860b166c37286d70d621bc441c88350ec21fbc3fa8fab060a38e420a89ae860b166c37086e51f1e06ec4f28f6d0419014e18280530dca1c5c20a8faf132e267477a899e860b014c03786e50b2628d451589a1060a1c1477a900514090c160378a2b0d621b9402989a107da1b84182923725ee3df2182c06f14561b9451a83ed1bc50b56220844506660fc2029c6e500a628a40378a2b082a28040e187170ace064c274840305aa28c43578dfc85ab1b84952820c8003192400040c79c4e37cc21b8e0280a7031c35f80530d62442a063d2f100a7064c03786e10dca0fb451a8053032605cc063815382a6290a163c1451efd0a260a986b319590a162fa85f31e41031e35f83ed23c232ca037c59300de0a241638705200901be37280c7050a01ba163cfaf05131b94107428587ee0ff4534405580aa360203ec07d035d031e063806f8dca10841f6806f1a15096635890b11ee908362b485ae83f345446ee41ef8b3606f490f883e818f0fd4372842107da1b841a88f0b041a07e41fe86e50dc20d4421083ed0b1616bc0638f21089a07bc75f83b12282096447b81390c063aec79741ef87ea074479086e50b26163c36b858b03ba06843f285a703de12445018a7703fb17fc2cd88351ee9031e370820d03f216bc1fe86e506a210841f685930dae1a9c84f86bd23ea17cc0638a030b363dd441a883b0fea1f04367856314ee398c4dd894c818f0fd480283f508420ec412c818f02de031c003803904720bb414040c79baa07f40a2852b018e111c6f342599baa0e746bc420f88420fb494f420d87fa1b941068a0314f61b5c2af8eea841b1b94370835107ea10841f6859303de062c0b983b10d7e25e46ea41fb906226ea0fcc3f50b26152c0f786e507fa15a42ad86d714063bac53d41d18d6237ba070c59b0dae1d7477781d7202e1bc2029c5690b5e48dc1d88052818f323c6ea8cab067e05bc011803f0072319c61480a50206) (ReplayFast.packedGroup 6 0x1430f81c903022444486837b162245cc346902d245e13dc7c68b0d155a2b9c2b7859b0ace1e6c28286c301860c6c32e8fc7224e1874353834b09b601ac3a086968c3f003c4f68a83010e1a3481686099f262c3226dc4ad0952154c22e8f1125c90016007800513d90ee62ce862509e63d5c234881d1bb21f7426d400595f600142b3859b21ae2b9c36e81bd1222243420e82090d1a40b41aa922f161a1b0c5568505042e0c9c89e8b1109ee18246d18d4f1b7636bc1b481f7070236746df8f2d073a0ee422e8d711b1608d475c46098b36182441388391fae1a1437946098ec23ad40ec810f0d2d001657d86dd037a166c487890b15061fe495a91a91006425c30487670ed2051c35686a90eba3bbc3fa8f3f03b21bcc7eb8697014e1cc432c861f0009211e27c87e10faa20c20bdc68d117a23047c98a8909f205ea418c56700ea3e1a3f1c2f117511e262cd92cd1f224a323bac5631fb91d460c681b489ff104c8ea440d8cee3f5a007c00f222a3e4c27f840d0ae2471c2d38a8f151213f43128775151910367c9800f222a1e2427f8f93001e44543a8840d1e86235c2a580db1e82169c34684fd0fc61b6441889f3162e40e4917905315da2abc43283e50da2484456748318dea40b44fb47e38b5627ea3a8cf93136e2a3c544879d103a1fd478187e1206a346c54644ff9f26003c88a84ff22e215c434685a709fa1f8c5288a49149a1d4436c80dd10f51f8e34687e303763fb42b18b1b030e0eea27fcf93001e445427f8789934e294452486250ea240d460a88428ea3199433483c9149913fe007911509fe003c88a8f930fc61d4434680750f1216aa3a8cf930fc616842848c570ea22c6c418862508d22dcc6ec48318ea213cc58d47e39fda2c623b2c58f0b22445a2d5d02d163115ee8168aae8a2f159423486690af513fe7f689fa801f003c27f85711c96169c7c98b0909fa2c043c18b0489ff003c4f28f93160218947eb881d104e3c0c75a90730d1a444c38b8b0909fe40d223dc67d1b61003e3f18517001e16ac8b885711f5e1a3487085a7085e3e4c27e884708f60fac4188f0501f62bb44738af10c4a43f4334876514e120c658c9241003d16ae3f18f930b56269c43b8a508b57003c28b8f930b56273c4f983eb1c7a22d22d5c5ab001e10dc28b87e310e60fac0b9934b0fc620c2439cf93159e1e2c56b45ab801e145c3f18f930b5216ac889855b09e213f43468873139e27cc1f588b58c4a276c36e889f8b361ac448d4873913e0fac0b9911d15ea2bb44398af0913f2b3c5698ad710e7189403a91050fc11f8e38b8e4d1c96105428b800f0b5216ac889854909e213f434687e307d6007482047e3959e29944e78ad30c4a4d1a28bc51722e215c4725868d0b4e3e4c27e87e308f5213e2028ce48a2f145c42789a714a23e4c43b484f8a2e3e4c36e8865130620d43fa8a91109d08260778208909f27ec3ce8b188a2f105438b8e4d0a2e292431285ab222613c427e884f0d19145e0de87172226145c346476d930649a4377400f801e1db48b885711c961a342d386dd1f2613c427e847b108e21cc58c89830c4a20dc40892c28e7f074c39f811a908f064456b878315a51db6007876d1f26211c44f87e30d1a444c38b86dd13f62c644c18ecd0f39227e007876d108e1b7c439ca9110cb21047778982908f06444e786250f3a436c4138ad71d6a1c5c83991130d191f8e0de85168edb269c7c98a4910ee1e74528881d082a39e483c8a0a8deb19a443d463f9a3233ec2188d0a8a2f1b741aac59b13063de4948400f86aa45c42b88faf1c96169c7c984fd08f6003c368843b086218dc60b8dff1b621014915400f9c961a3436e800f16322c6c2cd85630c4a246c920926708222a3c199c18721b1003e346800f066610f41fa90191086211442387d50fc620443b684111f9e2a2454686691231003e00784052032210c42387f50eda3f3c5448e3714b1003e2b8818b20fa06c437a80150822003a23dca5114921e0c526435586aa1c5c726847b0da2451c88985171382302a23dd1fb06ab18fc1aa8a5113f621943688ab51f261d4458c847b163521962b3829b1f261d4458c8b1b0f3a18942ce84f308d211ec4128dd9156a399410b848703ee2e021aacf9306aa1b4431b8c171a210d5631f887306aa219243bc78b149121ce31f841124cd219672389b686ab391c896840506a9213e4d38a0b14924d1c526463f82e620c48a3884f14a218fc655484f9e0a1eb44d3483195ea276c54888430fea3e4c3ce8aec8fff063c84281f28ff32a0c83c86dd1c92260a3f3c58f09a113fe332866909fe2c12289c18b1d82144a3e5c79b14c91f165328a590f3716f422886d50cc2197c85e42218bba1984110479981ae4a8a3c9c335191903360668fcc8ef74a442c289828c471324171462187d20a3480a439788a239543308f1083f70c6c0618c5c832b0c8c6bb842a82ff26ec3de8f3f0fea1eec777875d0b361b740fd86a91e3a433c379814d028e02fc32c8fd70c42187c72b800502fe3af20bdc9bb0f7e1d0c3de8f3f064601d43bd8a53032a046c1cb862302f605fc0a692728f17189486d4385870a344a2bfc57f10111e263f386968f0717fc3f0477b80ea4c2c215475189fa169c2a38e5f01b63e4c58c84b50c4a1d440788a8f201a30543b447518326)) (q (ReplayFast.packedGroup 6 0x1d7421687f503ae1ac40dd8f5714d9209e7688852900715a44014491892226ea402c3230ff315a43fc480389223caa3fcc42b09231dbc3de415d905a351a0a7c6b102ba053c2c2842d0922207c9374371883a0dc21bac4c723750dce1b9837508d91efe35c927a82cb105c0e486e50cde3fd40b243dd89321c620b2c4171e6607242b485150dca0f742ca87c509723d2484381650f7d1fce1468609099a11423f1cf0325f51f2e45587188f7f0d2473943dd9d0e0f72398c0ef0e624aaa223c37f0f7d0f763728419088e3acc1ee4631850a18c23e2c16d25911efe1c0846c8b6f1a742db85ae8f4f47a43ff479d9cf24bea066c5090a2a12d47c180ed039603347dc8e988f2f166c3ae8eef24763b5a03ec18b1e0e20142b6816b0a6201f41b78e7280fb062c783807c8f13131c710437186e23da23bdd0a51d323e0a1aecd23198e0d7467b431d863a0082276c28d09d91dae0b492c88e970f6486a83de8e8708c4972474182da0594359473d82c605a484247318402080c18346478c8e198a37fc3e901d5039e07d80e681d703ac07380cb043e439237bc2af18991ab6492892b0db247921f1c3dd1d660f8a354c6131cb9045e27b81170cd24bfc39e460b8c160c2a31ec4fd193d182619392328bd70fa410b828d0ed516ae2cc85aa8a57030c29589828b571bdc76385ea8af7072420b90e68aab14248ce4279840207fc13c45438a1612a2291d0ed0a45147e2f88f528a2319848bd44eda52e4812220c1670881136e27e8ffc8933107421f818f01f61aca21fc41d087e03f42ab81f288bb15242a58f3088933274686851f1a2d00ce6868c9d0066345a1d2c3a51e51100620d8e4e8783413c1d2c41b0aae40921bdc41b03920f8a1a2c4bf0b290c7600981892159096616e924d05bd08c633980fb1e2107b61418308836f37546bc839d1bc9037e06f907a82ff3de42bb415d8b36096208cc79708490016002815d001e04640db8f3302fe2964313831f22e21a340f68a8f07fe1004736831d151a158c3dc8a891e0639f437f41ed8d1a29640f68ca31f6507b6313831f11820edc4dd8fb50f761ef43df85630eba3bbc3fa8811151211748de92bf0a0a299435686a9151a0a341f484f71b261a4c94e86670e4d06de002811902ba06dc79991710d1a07b454783ff080238d454687b90f7a3c0c3fa86ff1eae19948478a8883db0c8c79981ed08561ef43fa8f5715120c8c21587bd0fea1eec777875d19461afc22e85770d9a29942828683064e371a0f6c8bf118626ec3dd879b0eba3bbc22e8a64836f003c0bf411982ba0014007817f22e21a341918231036e29ec553818b0c4e046458483ff080239b4582856301fa2c040f685911ca104660bf81b714f60c8c20e89bb0ae2169c27892f301b61efc3a1811900d63e4c22c907d182e18dc1d7837f1a2108c6191800f02fe06dc53d823116120ffc2008429160a1ef43fa8f5723962c02118c8fb11f2003c20e90fd07564ca456f41b7832605320bfc08714c21a320a6c9bb0f761d74777845d0f721ebc2cd81bd07ee1b747f78f77219e06dc0a683c082bb00140078fe5001e00140ae8a831f422bec488890d03ea22ac20e8b1121fa1a342cd8f93161a158c7ab90d7104a2b9c73283ab1f522ab20aec00f010e1a342cd8609030e06ec7ab815d103a207c73c875d18ca07820aec1870c4a13e47ab881d104a39e44088ab903c21a4478a8b10829b1bcc06080a723221d2c118402ba02a224417e91d0804b38fc2a58f40800b00140078025005627940a68eff13f5053676889b7039245cc1bd868d13ee26ec27b87bb0f7a1d7477787f508ba3d5c4e789f3051a141480a83e907621afc4ed86b11be900ae1fb87b30dba06f42cd87891e561ee43dd87af0eba3bbc0db83c1219e3c743798343014e18f4015815c828f06042cd81bd0dba3cac1fb88e50f4e1ee43dd87bd029a051c1a287a50f5e1d7477787f51e7e0e941e090cf107e1bcc7eb869700a2029c356863d093105ee2b7850509b500960028567001e0094346800313761eec3de875d1dde1fd479f8fd902f605fc77f86cf1eba3f5c34b86a70c3a01ac22e84490d1a40b420d81c90dca3fd433784ed0ade141425484ad09b6117c2aa85530d4a0d3484344ed8af62bb43cd8ace88bb166c3bd417f804a1a3477f817f08931c6472685aa82ff26ec3de8f3f0d2e01ac3fa8fd70c3a40b43dc83230ace10740bf88f911f62c042b785051de212b42548b050aaa154c233847108e6117422f859d09ee3cbc72287f30fc61c520bfc9bb0f721e940c08b6f0ace1ef43fa8f5d1fb21eec777875d0f5e166c0de86dd02fe1e241fb83c1219e1bcc224851111a623a446d88690a86085c5c44025a4b200948b981811da23e342768a708cb31674312879d08d2207c6ec8eef0afa1bca276d1731da222fc27680fb0ace142432c8a890ade1cc42158fb50f7a187431387f514b21b3c04986a70696136a398c8bf06320c7c3e24659917e06042b386251fd23ed452c83190f9513b620c85030ce613b42a99090804b0404768802514f6187e20e8208804b06042b38f2b07ee1ee43dd87bd0f4a1d743fa8f3f074a433c7ab8f991fae009475e4005801e27b40028b150e32003c30f868d205a3934586461f9fda2a0c30f917315f5187e86d8625223e2c32002c00f13da) (ReplayFast.packedGroup 6 0x145c5b043c38b360f0c0bbc177001d0f0e0c98567082215a475f85330db213a42cd818f22921a9c850891b153a0ca43ac86b286c72bbc7a2800f1eb240b44bd4199800206640478a6b20722a120ccc193011e0ec40cc800502e6478435f81511959066604785690682066481c8ad906c62a420ccc34103263a1c2b481c9082e0f8c36b86e7041a05142cd8567030206643b7872b108620d44149035081a1bca1b1c76f10850d06047814f15d107d620887fe83db18942b184f90dea1f8423485230faa042424640c78822110a000c0c703da064423c800114ba299c2b186d9268a227a000c08f0d86064423c8f3308220fc40008faf031e0cb421d834f22ba18dc0fa88d51bb907b64e889c50eea06420a3c59b02b2051a0e9c98f10e5031e0e986a1065207b4000c001018e0d045348643152240f478192fb001d0d06782859b0db21ac47ee86f10ac620bc53b8f03239629e437d40c78ae2062c45d9111082216340e280fd01f20d3c87d81f526820eb4870800f0d7e492435780c680031ccc53e88c5118e29cc0de86dd067a1a442cd86b1105e20d486b83510f4a1ebc1a087a10a7214f429b83c306c60e8c32085e30482181c00047338ae2062c45d9111082216340e280fd01f20d3c87d81f526820eb487086bf24924904063c0c71bc20e746c341ed904e07b42cd86d90e66003c2af90c7217e20bc41e89d28e6739ec2788411031e45243538f590db23e5c4178839106a3c0c3a287f50df62a4439989d28f4f10447a380fd15b51cce3328f051fba1b3449385630c3a19fc82989e11ca6278a0f6c411031e279c4ee859b037a1b7419e8edf0d22435c007882f0a7a158c8a487a50f5e0e8c4fa909f24420f0c11791cb0cea07b2350c1d3011e1f5c8f0871910e10efe2b8818b248e023c574891315fa056c0de833d0fba1ac41df83f50f4d074e14681d30ae21ccc194840b07ce0f6421e85a725b20eb42718c1306a6004c005818925c606bc0938f930135138e14685cb0ba21a8427680650cea138c183485798260832399cf33011e29ac0478f33150a3f742b18a7f0e3239320e9c28d03a61d9420583e707b21ccc4d68e8710a33b7c0074733a2521cca0e9c08f1362105c0e4808f0b3627bc4ea8fdd1dbe1ac42b189ed1d9227a4743883907c61d842c786e7041a05140e980bd0a0a3e72413c9b9135a3c144d747dd811e2ba476f8b148233060408c47cb8d4e1abc29880048f67434c34646918b363dda324c6d91305188627985238c4a1a42289c4691bb107d6979864921f9023e77f808e828f157c357852281d70cac075408f9da2051c43487dd0c4245c4357855f0f96023c42b88271296083c3678ee9105225343e0865d12921e6c7d38946811f1abc2af841d1f4207d497980f911c640142c880fb031e4bcc0c5885b12e21ecc107851302ce023c44d865708b2114c8c784d48c431f740a38f4510d21f2c310861f041e226c32b84530cba15544d54621924a248443c8621041e197449147dd828e21a43ee917112ae3ccc77489848fbb051c7a2886912621f748b9885090f33ba4493417f8cba05fc0a64877a4ee10aa438c6bf07da3892434c859028d2196357885d8abe25b242cc55f10ab1abc191896c90a33d1477489e68fbb3d144dc4147828e00123e5c1471dbe00123d9c85d10b61ffa348c6690d22202c3b5c7dd1e063d32364c5150b9217542e886c90ab2018c24a92948dd310947348e388cab1ba432a4435886a4c6a384c2a510d119662a888f486f71b941bd437986f24852317c00f14850e7e2b6876a84f309e43174365a50a410a107c5972501059627a9346829b166c43841479eb2083c0b2814d1da2253442888550b36051c1b2839e841f0774210820f0f96083c715842103ba1c643848165029a062c8f4865907ee1ecc42c84988cb3216c24c420f9eb2083c0b2814d03ba108438c856910ee15f63e28498841f0594107439f800624820b2c14d0b36059432c8365800639ec278856922e23e4c575895112a6158c2ff86251eae167423487bd103e20943cf8e65090e114c790852f0d4e05140b5891b129615f41b28725073e109232cce7b029a05942b480030b363e4c575850912a2254c49085630c4a19641dc867b1f69059621081dd02ca1c62309c6130929214e8668f5102122fb2248c53107023dca0a6c10103ba10840018491029a38ac38c886510a61c260b591c503ba39ec2b48515031611648f48f7309360eac04d80151c0a015c257c709095d21962488865092210841f681dd0e3205340c591e9083a126410281ff0406493c1e390eb11b90536248814d10cb000c429cf9310c90536429849103ba108438c85690a3a3e4c3e28499029a200c479414d829a21e2429c20f0923124471588531e660774001816b0a621a9c21087190dca47144bf8e7b0a2a3e4c25d8595141e49b40e687f5116e4ac452b86cc90a712447c9842103ba1c643728f331c56000c45e80030ad21dac7c98e7b0a2a0c8c429926d028a22dc8e2908d24f9124621081dd0e3215a47c981650006124445f48bd875e22f245fd26d136522f652b9234916b1a7497b4891a2760e3429640eba50e0fa4146834901d60c3225cc1cd09723d5243dc10517f921de42d8803109521ce2cd8ec9107e29f2432c9bb24da1eec97e8a7690a7166c21587bb0f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4872328d2b91489191e32383f707fe28f219cc29b0671191e51a84051489190e49489e900ee26fa08cc3fd023119063128a068c730ca488045818d6a389229cc6af0c5d14de2b48f608a571abc8f345238ae2148c57580fa886710cc8dd45238ae243f457590fa89c74714219c4c71cf50d0635783c30682432431c43cd8b86174433143cb8ca61baa1e1c6d90e510d064f086d906810efe18d852283b716647b887f10fd61d8c41a81db0b0a431a1c2c6250e510dd600f8ac4865b1abc4f642b38d5e2bea157c5a10f9e1d9c3ef92bc82df05bc822922883d3197468941b799c631341548cc48333319c6aa82a31b1902be68986f7198900060f480af036e07d40cc80011eb2064c14d903f02ba35a419680e1209231dc15782a3056638846cd91bb0c964042196c29b02ba35a481f91c505661cd463b42b3855e1e220dbc001015e07d40c98719036e3d6415941b78e32064c0db82b382e640ec00741b78536064c38c81b701c241240ae85690536331462682af266e344c32592930cc506de14d815d0ad211b42d792210d361a74808909518aa452c21d843305ca06da0fac00103ea02bc159829b07e6003c0a88193125d0ace057800103ea0a6c1f98437001e05440c98173193507d60ee800105360fcc21c83f10ad23d640ae8e7b03ea425426583cd0ce107d628a829b122a19441e581c7a526191a0a3c56d105a43d42f040af815e00040f481f50566071c2b891711f262bac2d384f1028e1b644c1882f06ea3c0c8e3907515b9071e196857115d63e4c73d84f11eb2071c1bac3751295071e36c8983105e15c45758f590536471c83a83f1038e25da196cf591cf613c47c9857115d61b644c1882f1e060cb41ba904b12a50dd636c8983106e20443b692c30cd21894543432d8db2260c417857115d63d6414d91c720ea0fc40e38f051301071e73d818b1c5619741cf857115d63d6414d80c3117644440e381c521261b24842902918e50ace159800f0b323e4c19689d706c71b64357855f0683189448d432d801e3e4c35f817302b21ac465e8cb30872329c18d86ad1e82156c85f42b39eb215a415989250db23e4c57589d703da2762159cf590ad20acc3588f971f262bac417892b0ed624b2159c0c3053605742b48f5905663e4c57585a90786427c91090a1202219d43818439189a4acc89b82ba8567030c2b485331d7e145436c87970a561ac44208145079e412c10692c9135e26d4373877a83eb166c32e875483df48b40a641e980021f5c14d808f07e60d7a057c001015e07a40f781f5056645c4920817f12f50ace42881f58ae206ec7ac8e7b09e207d44bd814d06aa1d6c575858110362bca0facf590ae206ec14d81f505661ac42cd865d251620e441a87610fea076c8de814512c60d8c97b846d075a174487a90111bad0ace73d865d02fe0c6c1c286a706e907d67ac80c31f261ac49458991106a158c84541ef93ba07a435881ef001e3eac3f5883525c107be7ac817f126107a60478ae9010e2634358817e815f00040f489dd14e6023c57491c715c20a6c1f8818b22e225ec06181ef001e1afc920899318ea0514057845883df023c57488ed031623ac0fa41e9800207a4428832d03d207bc1a041f5a3d207d20f7c29b07e23d642b483bf14fa255c35886910186197418d81ef106e05143c892f708da0acc2e185d10d3643d41418663212a452a1dfc29b07e238ac0ee818b23d21044399818f0ffe10ec1a781ff249e23da1a0cf590ad20cb414d89e71262030c1f886b10d2207bc41b81450f22197418d846d0b5e0ad4910869d06b640446ef432d83d221440f48f590682471c73d895709e21ac4061865d06364a2c41a88370fea1e4440891bd056a4b0c52d82070c3a18941d6832d0502025454543419eb215a414d89b9111a222c49888d72252030c8429149226e4884808865d18d6438463941e9811e27bc0478a851e660efa000c00103d20d047f68f8f157d0d060008fed068200040f484e303763b2c0078569032613a47b0914515c1138e0a781e8868300047f6834103d10d8e2b688b51e4d07a60008fed03d1051e0a3800e83d300041b1853713ba2afc8b8897b03d21afc9208d171a7e10bc1f3912f1a4507a62b88aeb1f26138c5798aef03d22b8229bc00106c614dc29c88511eb225bc77a84e3130914e600081bb0a72181e84d800e8a7300042b88e7b09e214e40c886b10ac62bac56a85e388d23faa29ccf930ae22bac73d84f109c6178c29c8ef5160d178e77a8b028a7311a435885631fd5138e1f38e7b0a2a15c42058329228a0a341d683d909c6215a29bc3630376061c76f800f0ad214dc57589f88a6f3d644988ab90ed239ec2ff850513e90d8e1b1808f1fda2ba2289d2e925f50d8e38c8fed011e061c4f7857103761f743588087131a0d8c55c914f1625136e16982d109b50d8e04787670ed210b43fa81450d9e44ec2b18b0e8333064c1b140798332257403c8986833301d40398aaa82ef18942894001800205dc0cc440d887634621b1c00f02e6054465a417786c6053c539859b02ee1b642cd85670ad21034296845b22761a9c0a2842d1236210430e905309f629ba206cf59129615a4536884715d629ba1b1cf9306c50f8e7a2800e87874524208818e86c7053c1b183c303223d14007902d0db23d6473d897509e2) (q (ReplayFast.packedGroup 6 0x1c5c21b8439085e04d2108c62721b504d61f583e5026a064c1088335128a289c18d8c211f261bd219ac3eb07ca20b40078517066a24ec49b865d080a37c219ac3eb105a003c28b83e5066a197490c451789c60e342194335943a1e2c0c8421184223d140078569066a26144b786dd130620d42ff8f93132108467a28211001d144e0c786b2866b3424601810f0212312c9a98c7a842339ec2cd8567066a084432e8649224e20bc41a86a71e061fd48dd90350da6199430e84c71bf508460c889650bfe1d5c42187e1129240d4108896a866b0d54823413587d604d40dc81e79336247c32e831b1b4e374c7c992571a3e369209ac3eb026a06e44e886c1126106e60d6814502d63c3c007413587d60f9409a81b903ce166c413800f066a248c324882f106a3c0c2ff90531256472c49643359cf60cd41aac65d0636030c6d384cb18b90cd636c81910bfe07b442189cd057f40d4108c6650f4d079e2cd89211356197418d80c3104e369c62e800f037f132c73d41b98b36209c00781bb0db2144c4938355138d04d60d6814502d61fa400740d38a12034a08cc31b116d03167f6898c814f145c4c4406d80da029c09a9171011e06e408c806d0842029c09a81b9018a0fb20dcc06d08421c64053813507e6035400e83ed09c214248b8808f111e28044cb86b10ace1b3c40f8e591dde08442bb8a0b0cae033426b8a0908b625b45038575077104d68b8808f026a06e41f480c506860c644cd41b9a2e20fe40514135811e04d41f4817b93fe0c640bd4135811e45c44cb8a031e56023c3dd87bd1dde06fc505889110e104668e1899c818b0edc08c40a780da04042108719011e45c428480251f260fbc1f680d506b204d416982cb066a0ae41da8c0f0c6e37dc6ab8d8f18d2029c062406d88421c6403682bf011e22f400e808f064610ac3dc87bb0f7a3bbc3fa886503721ac42bb86cd0c3a19dc0f38ef10d2e19ba0f3c08f238619020dcc32308561ee40478a0114620ff492a851503ce06e47c18a2e8d2f14147dd466f9416160c52642bf88421c6403683ed07e63e8404782bf1272247c3bc85790d190afe210871900da0fb41f98fa1011e0c8c1d8842b0f7a1fd442c866f133a269c3588fb31d0e1b344cc837b0c3a0afc15c82808cdf1fd4047856710e63d74518406d80da19bc1f481e3917605ee047842b0f7a1fd47ab90d303c60ff40bd41e3811e1a5c4488a2103c6281a34bc08f144a078c505415f811e000c41e815f1265078e0c381e28cdf01b42108719011e15ac4998ecf127515ae04783230ad6280c40b83fd25ae28dc3dc92bf03ce28e22b5cf2b0f761ef477781bf0fea3d5c0478ecf02f7282c4488a0682bf0c8c047800308563e4c3de8a070faa3cfc434406d88421c64047885100da1b941f4841b039219bc45d8ff50686159c0bd89370cba25b43a9820f02bd0d0e047899b0cba10ac107807082f70fa445d808f0ace10ac3de87f50faa3cfc4348e390d4e1abc1a587531fae051430e846d02f62922036c851011e028c2b3806d12760fdc9968ee90dd2057e0a288b48147023c4cf8f2b1dd201c63de89a70fea22447ab89a280db023c4dd87b90f761ef43d28eef0fea1f5479f886900da28dc2b590d3147501b62b38359011e06fc0c08e390d2e1b4c78f8b6f0d4e01c4036861d028a11b44538a49115215bc28280a307ee0e82051c14506860cec0af8e730e921c6c0518ea0917b24cc8e189388af33a1c146837a83c7197418c91cf03c615e479d48bb811e0c641918936863f023c18f8323126922364468938916f01d40c848b5a54e1a32446c2110d19222e3588eb686cf1e7c1b346ef8cd213dc37741e789ee079a43cca3d146e1e0c51c48738ad21dba1fcc3f9023121c63208c1490d3189403a84f926090c5e18b930d0f79216e086811317d5215e0888c3c83b7030c0a881da90a315c422c837f20f920f60478003132d20de002862e9067165c863482d8b2e209e357855f1ef51cd639a88269037206c5f8434f827e0d3a413ce0d185e120c703481b983e0a8c608481398b231c45f8845718d9201e6ca82a31ac11ffe00888328fe3002c1a742a9970a2e9c1548b32805b00b45d347eb9ac231c41518d948def4cdc626423d8dee08f46b7405b80b6068c99d47df8d3247d222ac4551a9a308c1268db08f231e4460247dd800e004406c47cf88b639da3d7c0b10582430a3d0c07518091ab63568ce28f2331340818c7c8f130164409477b8536036237bc23d0dee35323bac449001d1db66028c4d0222343a0a9c15313a91dae26185948eb335e4614823f1aa91cd639a8e09090a30b239ac47f090230c2395c7351c2d0a966088c33054a307a120c72b1c1d015612080548e531ca46c147359ac20a946ca42418e6a09041238c108eab32141528c888e6b3584618823f1b011cce6ae82a51b211cae6c982a51abd1ca66a282a51ad51bde11f8c228deb26a403a8a4a8d4b0dac35246f3834a04aa375c5f7100d1ab63568c7c87af0f5c35183568dcf18f42a3914e8d9303fc02f8e8c8d6b1abc007402d805a2cca02fc05f01fd1ab60848c048bdf0aac70b445588aa30441278d6088ab092c1248c30847b4d24124823d183500d62f78035047e0144240845522fd038e027810b01c51a8624f86368d2317f41678c1c8ce33b8c8634653806e) (ReplayFast.packedGroup 6 0x13c42b486b10c4a1b344128e6510622bac5204287934228ac3bc883683b30464036815500e628ac38c83ed1f42070650286b11f2607042b18a3e8383021c49e85711f262bac2d38a3f148213c42f1415580da01cc08c81c122e23d641624149829e29aa06fc6b10376166c31284f30d9a17fc40e881f0ebe20d421681d90de205540a480de838301cc08c828703820ec2162d1e1000a16ac76f89d4838301cc08c83ed00da0b4c42f886112e615c476f800520060b140a28fb708da471484681c085a701cc0fa806d02320fb47d082d31dbe001435890031c5615c47c98aeb066a10b40a28fb708da4714846924f0383488484f846103810cd63b3881f0d9a49bc3128a7f161606ec55c42d38b3615c453581bb1f262bac2d38ae315ca13c406e84690bfe1d7c404926503ad0b468f080050d9a207440f907b1dde20ca143c073023201b414382d112e6053c49442d198060b440a786b11a0e3e4c4f490a11eb50b464ea8f9300ea2b8a143c06d00e604640fa83ed07e6007414342c58d6210b440f86cd0c4a0b144c341c188c60702162c52d0b661a5a143c59b03ea3e842b881ad036a05140bc8551031a04e416982d1058a00147158169066a217c1434335866a06ec60181d71896040c76242d3835a15c40da8139031a15440a282d310c2217c787800502d20a1a169c1ad0ae206d409c818d0aa205e40a2859b058a0014715816905a60cd6459828685a706ec60181d719c21d6c084900a858b1474357874e838312e4010411980e610dc38b800102323d6400786bf038205cc0f3c82d248226a494d8cac83833d6400781ad028a3c3a08cc0730e2e10dc21c842f00020b4c08c8a33128a1ac40e083e7144e0c6c32e8368838300044d48a330d620fc451e86dd0382003c2b482c50b6e341a08cc2d3000204641be818f066a0f9c7a181e70a96159c416800f1cf6450435386cf1ece207c3348eef0aee197485b433580020b4c08c837d19fa063c000882d001e15a48a086a706fe159c19a86ce86ff10144cf437d9402265c41686b10ace003c7b385690cd22bac504411986fa0f9c0f3856702324cd449b8eed25150466684811918050df667e84071452267c35887b70ace0cd640f8f671a123bbc2ba42d3800215c483e81b502f20b4c1f3837f066a289c519837d12890dfe500893313fe0df632e86b106360da66d48da72442404219ac0010ae241f40da817905a60f9c19a9335126e3d8c945433599fa1b0409b42d385a628f45198ef514190b4e1698a03081233f2169c2d321ba2802169c40719f90a2e0c080d28373158c88140d38b3a39aa039c0d300da1c6403981b907020dfc236828b07020dfc236800521a211b400280870d5e45c40e983e9004a1b0c4d8865d057335cc7b741b980e606e47ac828b80da034c039862f03cb083c44d86570cba114c2aa86c2837306e40028f5900e506e603980d30e3201b404381b922e2074c0128f451361074e7a289de83731abc1db918d13260d441f781450c3a189c0d68793137d055e1bd82eb05d20e9209ac1350d4e20fc1a888350c4a1dbc0a5c89113d104d623681451fde1d7c2ff86bd22d102fe09a86c280e7034c036807307020dfc23682d307020dfc23680051e8a06e41c0837f08da0014357855f06fa0da41ac833505360fa416882b903ca2144868897d14ea06ec76c8ccb19f2314c66f8157029602fc14541b987020dfc236800503721b0c1f481e503a643444be41e58d5e4c3c4ef41d38d5e0e041d590d115420c8467741b988da04d60dc800480e7034c38c806d00e624f409a89a103a60b4c0f28f9309b60b2c51f83559482418450242d3906e14e42cb833507d228d478688350fea20ac140cf93147d074e09a893d03a615a40f283e9146a0a04165c569113a15f2162cce118064c4408782c518950a064d08f611409074e4d088370a72165c0e983e9146a42c478641d38d86197418d8da71ac636a209ac1ad0b6a0514787862e80e701b40698719026a074c7a2800503ca0fa416982cb05a20ae4337807306aa217c2b4857c80e7340c6018cc318963354039870883a7074c00285b5125207947c989e90c4a0c9c4df863700ee30220e9c281066a0fa40e989de866b06e436142818d5e0edc1a883ef03a6189c3d5413580da034c38c81351e8a00140f283e90cde0cd414083f5083a1aca35ec76f0ebe3fba359c94f0f3a46a2337c97d180601d47c98af6850301b406981351e8a001419a83550cde11b4353838b06a21874313828112b919be42f88610e810d562b48f61129d0cd673d8ce11806043c1e78c4b0d4e13248dd41e58d86145c35e41358e3201b409a835507d20cd41fa80050b6a277c20e89291362338460192fb021239e40f2435580da04d41f48335000a16d44ef835510fe220c324c569071b1f1428943559362100c67e433587d21abc0e989df06a218743138c8d137d074e35781ad071a341a09ac6c3026a001473d85b506aa24a209ac6c30cba166c2af86af0aee20e441a87ef0fea3dc429086cd028a114c30e8625035a24a44f483550951034e21783e507d610e421b8717026a3d64007882d01a6289c0dcc65d041d034e7ac800f105a1abc27081b9066a05449aa918d03a623f406980e8866b1abc2cb855f13ce274496683511072187431287ef13ea14842859262826b))) (q (q (ReplayFast.packedGroup 6 0x33616280bf02022754358887f10fa2204441801d019a27ac06f89e9012644ec4df8145237a10b440f40bf9f2641440fd40a9803e021c00f80bf07d21b0c0f181bb012a01b4035818302fa02a40c2c0050a2e15a440c8f930f7e026402c805d1cc21c1c32a9156830724a4061817f0cba1a9c1968433237639ec2648c50817f02fc00f8086817f078c0dd801f03be0254036806b017e05f40548005018315a440c85151f261efc3ff80990026016402e81cf0fca398425b9156817f0dfc4ef40a98ac23e540a88196812b45c405f801f07da1c647d080a9011e01b4060834114020c8c35880950c8221da04ac08f012a3ecc4fe40c1800602a68b880bf003e0fb438c8fa10152070451540a9817e007c38c83ed07e601b42b8806b15d63e4c2d384f1015225cc4c480c103cd02a62b885a709e23e4c5758fa100d602a45358a8114fe030623485630c4a123473288251eb902a62b8806b1f422bac7c985a709e20b2c40c851501f6166c0dd80a915c6240458586b101ba0e940eb814525ee170c2e585d10d8a12e4702831c815315c40358fa115d63e4c2d384f10596206407d80a9120a16f406084950cc2197c2718f25033d03064838ae50c4a158c2d083b7053616f4146863119b62dd4697865b030e07f439286db08d61c9a054c6250ac606ec2d0859b01ba3f2482f87d10fa614fc0c1818520f61f342c18797113e246c22580a90966199c06088df25890b2e002855f059629ac5408a7f1f56189494c87ec859700142af8fc315ca2b8c06e862505a1078e00f8718817f45c416583e9003e1c647d081e3017d0b6645d8864817f0b2c1f4801f0d86197438c8fa100da02fc16c862f0a6222443538389147d0b6632e801f0f9600142bb8891107220d43b087f510560b6205fc6c30cba157c3578577106a1fd483f80bf147e02547cc8a14817f147405f42d9930e053453f42cb85960b640c5808f0ae201b40358aeb1f26169c27884910702157c3578ee9147228dc36784690c4a41ba1c0c08f149229342b186250ee21b4a16cc2cb003e1c6416c856b06810b66165801f0e323b3c2b5838a8597007c1f78719070228d436e82d9140a3e4c1658a3f0a7218bc2b1846685b3007c49e806d00d60b64298816b112247143538a3f08a6158c31284f92152123a16cc6dd003e14e4317850f0abe165c419882f107220d456587ef0962148422982d90a0a41fc51f43818702062c00f857100da01ac5758f930b4e13c421b8491000910de2af90d115ee2be43128fc91cce15721c0c7cb0ae2007c036806b15d63e4c21b80050a6205ac1c081b102f210e42b1862522ce20d441f838b14ea417c57c44378ae23e4c57587cb003e10dc83f843995ee0dfc53f44378ed220d4419883f0b0a0e2c53a909d15f10b6626782d909a110be541808f14150f0e0478a02871725f4047893a8683253c0478932851329fc0478a0683cf261c047893e803f1c5c21b8439003e3d6400781e703ea1afc1a09171146626a40b9828886831afc2af86d90b2e1abc1e188330c4a20bc7819035209619fc33e8dc70a06142c52341e7803e3d64007871707ca0fac0f38341147a289c2cb92cd106a3e4c83f8a4a8683079c1f583e5003e3d6400787171f2645c435783410cba15dc41c88350fde3dbc83f89f4868327448c68ac483cf007c7ac800f0682157c36c8597078620cc312882f1e0640d482586651f26079a1a0c42f003e0f947ac800f22e23d047c982090ab6166481b8340813f165c04f43898ac618946904335a0fe20d20f3c3c9148d027e36c855f10660f0c41786251e06412c54391fd15fd007e38b843700da007c04f81f51f2641440fd800f0d7e079a0fdcf930ad24b2423691c5041a2bac04c909f23821a642f6409f87d60f9400f8717086e10e40368f930ffe027c007819d105a07ec51e8a4b05031b7414041fb9c7a3d1419a81fb1261027e04f85150ad21efc3e2809900b2490c4e4838b071211b21bac82d001d007e2b88717086e10e4217806d00d63e4c57585230b4e13c400f81f506ea0f9c2958a33128a283451e8a4b149e03742b1862508d213747e4452b90f214ac5168a07127e291c20380dd1ff614ec433452b8ac61e0c312923f14110dd62b885a709e20dd45198a2714961ac42ff883525150dd61ba865d0a562504523831b1f9514ae3c19053127e211440886ee86eb06443c18a22803f15c42d38aeb087210dc38b83e507d6007c007853102d6145c353838b238a132429681910a560dd4513452d8cba3562295c1910f06189451183511585007e1f583e50e2e083c32e8191105a289c56287cb003d136e36c89eb0dde402440543bf925227bc4f489eb24e20efa243ce3d13d2277c19689ed0dba119e3128dce88c31b640f641198c4a0462204c00523c24c521f8d18d0009052e1b9859b110621fc4ef814b0dba1efc312856309f2246c35391bb08da3cb422981451fde1d7c3ea848708ce11a44f5866b0c790e963ad876320f64c0a1c6c1bb14e90dfe83c88751cf21abc97d800486fb1b742b186250b360cb448d436990960e3219ac597032218941e189d11e8a289a169c20f13d90a1e4848e4925990a0631281d98a5620ca0e3c5c1227105560818c7a823319742cb8e2f258501ce28a81c680db01b4039811902aa07644d08a2b050e3d6449e82811cf6) (ReplayFast.packedGroup 6 0x3c6c99740c1a16220fa05fc18701a502a620e845d0b51028e43d8bf4813f1474047815102a50256353891a8117070c51a407188d2158c2d081870afd005e00b8faf002e444c038407fa3b24622038c071002e16ea038c07f012a022c038809f082a248405189251dea445449340a3802e077404a808b00e20f9449386dd00fe166c00b8e4d1256158c1c2800e813f005c05185991262005c72683631255025600b81dd011601fc03880171c9a003c71e8095082a027c0b986af0d7e445465e815913b226b44eb833313a5027e0388095082a01fc007808b002e39341f283eb0d5e34fc04f901f2232272a04fc0c3079e05fc4d7409580fe07d403f8071001e022c00b83e507d602a43578095136a27e40f789cc812b005c72686af012a027c4dc409581ba0252054c00f1c9a16a4938854b082202a44f889f902322732054c00f0d5e07cc06d8095812a189469a901f1a7d02564fa81170321022e00b81dd00e20f8c03fc0171c9a01fc4d18071123e269404589a908d213d42b180a3082a265c3578fea8117005c7268461134501fe0388017011640b44a0862508d2028c2ce807e8117005c726893f148e022c5258415140e0254051c1dd001d02560be85970d5e3b8451683e507d628dc1438a208117414c42188450fea20443db86ef145a0fac510407f8a1e3762038c01700fe022c03880171c9a025405181dd106e02a405f89e906fa277a05fcf45015328fc4d083551279028e04a83ed00e201fc00b8e4d014602a4494814b090d02a600b807f012a0fb403880a31c9a02a40f389890c4a16742348f451bb220dc2238bc08153005c03f8071012a0fb4051902d002e393457b918d106e15a409a40a789f2415a051c0fb1c9a28fc4d0889d127a290451a84f910621b743e98eef10660dc43df8836812b01fc00b85a90a923b6a038c07f002e01c4045c6730dcd01c603883ed01f6023c03f80171c9a000c0458341109a24ec0f386250dba076434687bf06e1022e00b80a3205a023c7268a3713761b743dd87bd1dde20cc4398a4880e3005c03f808f1c9a000c0388341123e079c4a084010cca0ee2038c0171c9a023c03889a31a3e2b32038c15f002e023c72683c108020bf41bd808b00e20dcc743408b8ace215203fc0170b7601fc00b8e4d014e022c03f815b002e393404a80a9106e02fc06089e903da27aa05fc38b017e2622060d02d15ee2c2c05fc7e3111102a62cd90c71e8a20d483f89e8811701fc00b8e4d0116029e4c689ef205a2c3a045c07f002e39340458837207e13c404a800107d21b0c05384db1251029e36c80a9014e079a054c6d901861e5c406884120961c7c9614095947e268449e88471481022e36c87e90b2e431c4178f03206a1944000815107d20efc361407f802e16ec00b8e4d00fe13c477f808f149626a44a28a4f10621aac3ed407f802e393481f808f1dfe292c4a28a5120fe283a038d02d149101b682d902080bb017472f402590721d1408d401f80b201747304017802e009403881e3011e02a404a801f00da01ac05f83ed003a037c078841b03921ce407d83b1031e3fd4072812101d201fc73d808b0c6e303c35f80c10d5e37e206fc08f140201ac44540bf80e202fc8b980bf07d2005c04780a902f502fe012801700e201b403580bf01e2023c7ac8f9301823ba451c828b146d03060478381149a13cc52440bf802e0094054808f14063ba44018a0a804b005c047809500e202a44cb81e300da00948b9899e804b023c4378ee9004a269a038c07103c6005c04780a9012a007c036806b017e037c1f983ed01824cd471c881f1cb215e444640df80da01ac00b8071011e037c1f488bb032a24dc32e820f0ff21a3206fc01f002e01c4060838b1dd2200c34640c1802e01c4036806b032902fe0ca834080e302a404a8017011e265c038891f0646078c00f80bf07e62674358885d0af2269a05fc017011e0254038891f06460fa41a14071802e0254047891f003e0fb44cf8323011e0fdc77480710845005e04a801f00da01ac00b89a1017e222c51540bf803e02fc0f28f59106d02fe054801f002e281404a871900da24f405f83e908360724361865d0636083c41b856906e601cc0ab8dbd1b3e369c1ce83b504be35d205fc01f002e02540608891127a02fc4d040c1803e005c51a86dd012a268429c862f0b2e42c48634017803e02a404a801707e60fb438c80c1058a15e40a440c18e3226c42bc82c4804b15a440c8498802f005c00f8719015201b403580c101be0fa401286c30cba0334002889120560a2206fc0c1002e007c04a8f59000a46340e940c1802e007c38c80a9012a26c40128f5901bd005e00f801707d21b0c32e8719012a01b40608185019b1abc15c40c1803e005c1f486c30cba1c6437280a9012a26c449481c90636030c066865d05a5005e00f871901520254036818301823d1400285691032224482a8099002a005c02c805d095e3982060c71914ea03041f84183803e24a400f87190296037e4ef81bd0dba166c1968005090e3c34287855f0ade141441c891b0fde18741e78521017a114c26884fb096227ac2ce87f6819b0dcc0ab8569212a01cc63140a981520fe404a847d0153007c043801f0152025449e89a11f2602fe8168a3e815301b400f809503c602a41f683f3053603342048087017d)) (q (ReplayFast.packedGroup 6 0xf7a032c6af23b63d7a00cc06500323d64368401980ca028400c80e101963d641f140e19eb2003c8898f410e2e152c0fe8a1b080e448c4fe40cb81963d6400780ad03360ea40e140cb81da266200cc0a100ca3d640078019142645c47a289bc814302840328f59001e165c35786dd21a6226c40f84531dde1bb432b8554815b1c5c88940a180ca3d640078337003202841d480ad07520cdc00c80cb1f2618dc070859913ce017c1c086570b9903860c08a988197005c91140ad9eb2003c357899f158e207478180cb147a1b6402f903120a602b2050c0651eb2003c1d98f590032181431b86bf01d638a2033c7f12261019603286d11cf622e41d683a701420064070800080cb028403380f502de00041d481d3001e01940cbc197077901961d4801700ca270a0e9d18d0387270c202839883371e8c0cd8405153d066e3d1903d153d065e0a2846d0d4e03020b7c717002e18e207ac0a100ce006446588cd01ea2aa40b78181032e2a540078fed14aa07742188648832f064c1d9416f870a26f207ac01900ce028438b841514aa06ec4ad80f50326061c1d98a95001e2aec2298569030e066c3b78aa30ed2497490b8aa481eb26f41d481dd0c0e2a6a050c0a10da239ec2b488b9075a03d41d3801700323a1c2998ebf02de065c07087ad0d62442471c8a0d103e1e7c2898e3b028a4b22070c5691d7e14cc28a8017082a1c5c00e870f0e22083c07093130b2a193c25e8f25097e08648714197867a005c77a89971bb610548cf416f8ad2267c3588567030205bc51e89691ece280c33287a70cd228e20b7c99f0e2e007438782c7041d02860338019142603b44cc80a1082a286c2028a9121b607f44218c0f2026003a050c9990ace02844fe40ed8752284477a89fd082a05bc50d40eb84760d0a033c32903de006403380cb00020ea407580ed002e0774221800f07ea46341ca40ed8032019c0658001075203ac21880ed032e070c1d48017105a003c2b48abb089a0da42028a910302436c0e98daa8387084449041978862005c8da8d0a81db21ac43689310ace3d140608f99001e1a9c40e846d1cf205b483c851312ad03ae4938567130a1b643138f991e1220748da8f03129a40d482586650f4e2602065c0170e2e4402033c32900cd031e1eb818480cf019c1d480190196031c07583a902ea065c2b380ed0143100c0e1909701421a9c357814508da003a0bac0171b71032e03383a9003210c438b80cb02ea0ea44278197080a2a440c090db03a7210c1228fc0832f0c8448f4175847622b44a288af1352189c7f38fd7141a209415c8781043e09441178f93258d032e4cf893b147a03ac2b383210c4e3e647d2881d14723c0c15f406780ce032a076c321126503ae4cf893b1fce280a065c01703ba110c00786bf07ea104c2c0839280cf1c5c00c80cb00ce03ac076816f880a437429e8ffa81db0c844a240eb864224e2033c7170862005c6d5840500cd032e51e8a290c4e1b6435886cd103a3c0c81a8f4f209602b63328a030f4e28e2033c23b14661ac43138db7244a36c2032c4050c7d016e0d2885280330f9c20587370eca0a3419483d900ce41ac00c822100b601941b6800f06520a341f3840b07b20dac16e86570b2e0e741c48f451435016e1f3840b051a0f6419487650e6e016c033c39b09c2019c1a4836b0dfe03ac16d82dd255a032c322861501da19d2033d06b22e20eca02dc3e708160a341ec832920d6088400c806506920dac16d82dd00b602b40cb8067060647da033c28d09da48140e9905c80cb05bc00cd1c70031017e2af890280b70c3418386150c8a019c72f867480330f9c205828d07b20ca483583a90ae2006496c825900b62bac07f805f22ee05d40d7405b87520c34183861500b6468403281752111088620583e7051a0ca439b906b0dca1c5c2de84ff1c96413438883b301f61b143368220873b0e044e1439b881e1c5c22143999dba270a1cbc4c70c450e5676e893087273b7451941fd9dba286a00cc1cd003207f21c8c01306a50e26194828d07ce0db41b5800f05ba165c32b8380870b0ea400043818db21abc8f190d282df41ac1d9401b807205ba008c01b00210df61228bfe80230044004801906c50dee6ad835b1bb50dce8a18e95228109662b6828d07b20dcc78c869d23ea09641bd852e86e71784744837286f7133416d436d802e0a3498e832906de0db41b5853506e70b6c26682dc86c74a144aa43558d6e0d2a1a1c62b24bd088600b82208667005c380432d9ede271a18ec5070c6d07d62b687c30882437a0b3c16703e90b4e03b8cba85a301dc8f742cb840a07fc0bd42c5a3d212620f7c321086a07ba15cc4110a250a4e6938d2b0cfe339a145c6771b890a1e10285c703fe176435d817a841f152436285ae83fb0a4c2c34183830a496c0c141fb802e34620fac21b02fd07be2068ce280b70eb402d41e5802e344a0f1c01719f5031e00b80c683b3005c30441d3802e1e620e0c017143d067e007842e832f04743294195802e1dfa0c2c0170731060e00b839482ff005c1cd417b802e0e4a0afc0170721056e00b91ec82b310641cb41578072067a0a9c0172371052e00b8e708293005c685413587d21fca08cc01719c5045e27c883081fb03f407d908481d3051406940e5941a023c54240df8b2e1b643388a9081a7) (ReplayFast.packedGroup 6 0x46521e4c29b0799051e14d814687830a6c82443bf853642520aec29b02b90eee2f5801a826b04d400d41d983b2006a193c32700350ede2bd801a844b0a6c112415982b2006a192c32500350ece14d911a875b0a6c86143a9853618ea1d3c29b1e45013614d804c874b0a6c94443a185363bda1cec29b1ac50e6e14d930087330a6c80843958daa006a1c9c451003508b614d822c87130a6c8d34385853646c21c0d0a700350dfe14d909286eb0a6c87b4371853639fa1b6ce5500350da632f801a85af0b5c00d42cf859e006a160c2c100350b36166801a85930b2400d40d781ae006a161c2c300350ade15b801a857b0af400d42918522006a147c28f0035033e067801a842f085c00d4229853608a2171c2e300350d9e330801a8433086400d42238446006a16dc2db00350d9614d866281a3034400d40d581aa006a1b1c3ff074103663ee80d9058e02c41ef4361981e336207ec18b075611040d880cb02c203f44c5802085170a2c265915e86933d743588367103d0d0e87b8601232a06b2155c65d199103ee6898cc50556338a07bc0fb01ed0cf607d85b883eb03ec0fa433781f60d8a19ac0fb0a250cc607d92de865b03ec1b8432b81f61cc203ec0fb00f90ca607d873c864f03ec288415981f60562192c0fb0f350c5607d9086861b03ec7a4430381f62fca170c0fb06c9020e07d808285bf03ec8b242dd81f63fca13cc0fb04f10b6607d864c816b03ec05a42c781f63a6215fc0fb0cd50ae607d8f88853303ec792428781f63cba078c0fb1cb503ae07d85dc804303ec01040a386623d64007850f22e203ac36880a3050e26a450d8561030203c47c98a4b24fe20747b28a4f1e82151c80040f19eb21ad2051c0eb050e028c7ac86d1002e006400d8f930c6e0c543138db081473d64368800f002e45c44e1935514b603c45598f930a122ac431b80a2850f3d641ba40eb9eb2003c00b9171087a0fd415f82b900020a1c76e80eb0032006c18a86af1b6d0a1e00c921b1ac60b1c1438601045246bc004829902f10a1e00c801b050e3152163c0190036456487b829913290afe15c8f59001e0afc00c801b0cba16648b8855f0d5e03349458839106a1fbc3fa85210aba1b2c22989f50c3a024c2a142bf8572005c21e83f50032006c36c91f313050ae600b843d07ea3d6400791710032006c15c865d0b2e3b4a15cc019003626a42b085970cba494a143c0170032006c0bf815324360a1c4ca428d8b8e3f52050c0fb01410a2e6b085ef1b610a1e00c86e284b30a3400d42519936341c1b08cc28443326c2778cc283a70bd409541c383a6070c00b924f2249087e193801a8423080c0ff923121f2006a107c2dd132a006a0f7c0190cc5074e00b80190036175410181ff0b8e198c95941a781f6080c86040fb834e03ec2e985c5114613f433180190a19069e07d85d70bb6113c2e282310c790646195801a82f3069c16f801a82ef132c2d641378b22141426840ad85c2452c00d406581ce04aa00dc0ad00ca000403280ad0036023c36187170d7e0c9469f4065815a023c0e9851d0d8604dc0bb83a9050e07ec2b8808f03a606442af850f0d861c5c0328ac50aba471c40e8a6715d6061c7b28ad480cb15c40e981910d5e157c7f6862500ca1b2c1fa881d1e062bac07d90fd20a6298a0bbc1d3032215740bb808f03a606442af850f0d86207440f8f031cb23d3c81a832d1ede26ac3328f43079205e47b289cc82ef023c0e986c302ee207c72c832d1ede44544e84177a1a6074a09bc1d303221abc19a883e815b02b409b86c3234a07bc09b86c3015a0fdc95b413782ee289c0f7813713fe4cac0564177826e10544ff4137815a07bc0ef8137080628741988017073502b60bb81ef0322074c312856300ca02b4513417783a6143c1078a230b3a07bc8b8899b02ee0642107c1ef01e2021c4ff41ef83de083c51386d903a606442ae881d07923c0c836420f83de083c36187170b7507be0f786c3041f0b640e941ef944624dc0f78415144e11840c841ef8842288c4ff8191041e4bc405f81ee841f064423489ff144e074c2b1850f0b3d07f60c591e883a7074c00dc5691e82006c0fe86c3011e24da0fecf5900364bc44b781910ad21e0c575896a814718942798e0c8037006c0fe89ff03fa028c00d8569011e1b0c7258a6703221b640f68aeb14c507f6051818b23d207f472586c3011e225424c41fd8146062c8f48e2b03fa1b0c107934d0001083e44a82b883fb10847f240a38322006c05181fd082a26ac2b4848b12b227fc0a78a5d074e078a0fec6c3011e40b44cd40a3a05a028c0e0c56915d5028e4e884611399006e2b4801b0322028c51386d903da2bac51140a38322158c2b481bb030e3fb41dd8aeb15a9006e00186c31c961c5c00d80a308260dfc4e38f8f245e2adc0e08958814715a44cd8f611439006e36187171c96103c8fc92010ad204043729095002e1b1494286e5046249ec35c91ff041e0bac17e801b014507be00786c283a7003c361808f144903b618980ed01e9070e470808f112d066e467808f112505be0b78dc11b9219e46e5416f82de1a0c33e8dd082df0a2c6e140f5984a1a043438e3281db19fc3448e3081cf03cc07340eb9e8a270a051cc27014604240878c4281c31a0c6d840cb81021d4200cc017003233ea050c6e51d32)))) (q (q (ReplayFast.packedGroup 6 0x6140e1401984aa09b400b82bd099a192c00c829d03dd0066207826d04aa0af42658019040600fc05883c1033a04cc073813b0a3613140be80a2857b0954136840f0032005c07d8019016210441d6419d84da0954208819c853b17e4909877484db09542078019002e07a414e8cc50e4233ea12ac019081e005c0df81b71192103c00b801903a74ccc67141bf9a26338c1568c4c8353192c1cc417d8dca0e6a0b4c0650ada032a0b1c54d0a320e0a07bc2e503a502ee31285631a59022e04581bd0719022e0458a0480cb05a41f8406385321c5202dc01718ed01367c986371a22013400c9260809b01346718f930c6e344418d86891a1e14244af404d881e0ce48b8843080970c3418a4045870e0ebc1c386bf003a145400b804b008a0134059803f1d5a070c02d820f116209b412a87df0762058c01081a9060e0c2c385842e80b70cbc3bd821e809b02b40bc8375085901161c386bf0a2a427c910801d0806005c0e185f90532011420c841d075e0ec40d281a102c605a42ac804d05ba02ec3c880f700c63e4c23b404d81664c4c2624045870e48840e185f9053243a435f804b080616c40268377037e145400b838705b622c43fd826d04aa011434b830709ca15640d08776809701941c381c3003a488435f851507320af412c828f00b6012c874840302fa16c419582fd2626208c098417d85f21bcc1d8405b8bf21e14164804d07f1012e1c3801d00ca1afc28a804b07660b22025c3870d7e3ab420181c300b612647e9803900960ec202dc387003a019487486bf0a2a100c05d805b009a0a3c12c93131046169a02dc3870b620ec417382f900b502ee1a080030107069c4b94065870e1afc28a8403002e070c0418375056e22c43fd837904da01143ef82c1051e09641d881a102c6156424c80650042018c429838b06821c0c17d80bb1e16069a05dc34302f9020e1c3801d0d7e14547568017038602ec1478259075e0ec410f816302d20b8c24c8021039e08cc1a284050106428205dc387017645c41d840bb870e0074201801703861afc28a83bf05c60ba417382eb06721c541d8855302c605a40348021017302e405d43dd89e6349a1bbc21f075d0d260ff8203041d095e1bb81b304ae464a0fbc419002e4a1410e837704620fcc1ec41d189ee13e458541a781be253c49e8f8f07d60d640d38edf0d1a4bdc2e591c5002e3e4c3e7913f130d069e0a2893d01be253c7c783eb0ae21ac41ac859b18fe13c476f81d1075e08ec7c98aeb130e26242b1862508d20d2489381a70cba07da0e8c01706b207447c98987214218946f540c5818a037e219868d07ba263420480df12f9102649e84330d1a0f744c68409206e0faa219c43307ba2632219c6f90fad0f760cb8329802e00aa0cbc97d032e0ca4774868c832f24f41f581971e8a1a320cbc3eb032e24f2194c97d127a166c0de885f07ba25cc35887b51dea435c1fa894f0ac64bcc0c581e70652475a1eec93d0b3614c43538f0d106a459c7c981e6873f25fc1d580cb0dfa0b820bec56902fa2bac572417d838227540be8e7b09e215a47c98f4115c625cc234854100ea159406e8809028a1f5424491c483833e4c7d78f5915c607045728973073e0f740388a6a87bb070c1ee4431876a33ea217cd251a6a302c22b8cd087e7080c14b83f8806335847048e1b19622b0401843eb885e0fcc4988717002e006432e8e4d1c4224ac1f5914c87e70fcc49480190cba10c4219892d105e3c0c68d9034886710c483a882e8863322c2cd891e885f0fcc494442d843e1fea016c0170059108e1478020801f003c4f6808f134d10861a189d4882b005c5b6441382d62362208c7170145103e21d92ee881b1d5464b43eb87ca495a1f4c3431455067600c80b103390d0e04783eb068613a40f14343811e108479983e907ee0d0c51986df081a28bc2b885a70a0206e4516440d811e10348b88938881b0c8c0478343146618847c98a2c8687108479983e90316023c0e1841d066a47a47748a3085a313e416842d389e60b4a113c2270685059e1d5816685b743e416d42cb8596070a0adc15b0385102e102869d01d50b8e62a82e288133b0c1fa8edc818b0d04062893c88032c2c03a89ea87c32c2c0478a4685432d8c5d382a117910cfe0028a3a80bb12d402e422d86b200020d3c563215501c606e84f500e105ce1bb822c827b005c4b088f702e604f48a4407980f2190a0b7c001147d043602b81a6820b04140868c3b022631e2086c10d0f19041e19f8ce719020424603406d82de301c083806d17f105be0b78400858f1adc2984099858e0f82036c5e710b5017602e806d0131017602b805c813b11e404e4407850e1c52202c3af0762069413e44038a521afa083c10d020e2fba0b7c10b02dd1006620811510ad012e0b4804a820b339c627810519010fe614c92e487e7023c48f43f182c600821f7c08f13510fb6314869287d7000c50043e99452023c56c416f8bce31040818c6081eb17f41f340ed82de03b434280f48707186c075436387060dac739429b90861ea41b140d985360362113c29b044d0d0e14d834287cf0a6c74d428d85360a3200dd10d00350cf619e801a872f0e5c00d40118022006a19bc3370035006600c801a8307060c00d43e58536374a0cec29b033901ce14d807287c70a6c3ee43cd8536) (q (ReplayFast.packedGroup 6 0x1f407d8289011e29240cd8a4b0cd2017a0cdc019011e3ba451b843504b245cc18b81e681f703ec00c808f13462284144818b1f5e47a424c846081f700647ac880503cd01f600c83e0809b3e4c00c807d011e498431b804d035101f600c8a1500fa1c6450d8f010db20ffc42481b90f82285c88f831f085101f600c8a15033627f41b080fb07ee3ba403e841d03590d8600c819b13fa28547d081c9086a106c1da9173063e3e6a0cdc0190006285203ec019143228540cd83b5075e14c4209816b0d4e077463f80030e3227f47d0807d08b203ec18f849b07ee0d82230c0190e31117601b803b05c5115600c825f07690e461c8823884f709ec17b820e836706240b081b283d722940f44017802e07aa070c01701c1074e00b81d2837f005c0df40b1802e02c21a4c0170691066600b81988063005c01841f9802e07e2228c0171025113e00b87ea854b005c152444d802e206a225c0170e55090600b82408517005c14543b7802e0eda050c0170141112600b87a08423005c1084447802e1d6200dc0170035110e00b931686e7005c1b94397802e0e5a008c01700210cde00b83368883005c403443d802e1db221dc0170d5910e600b87908067005c0194171802e05c20bcc01702f10f1e00b83c6886f005c99b4435802e4052170c01705c10b8e00b82e28867005c942440d802e1032218c0171aa10b6e00b82da885f005c73a442d802e3162208c0171a89103e00b8c708813005c5e34405802e3602201c0171ac1100600b8c7487f3005c70943f3802e37fa1f8c01718d90f8e00b8c9087bf005c6f343db802e36421ecc0171b590f5600b8d0c879b005c6be43c1802e324a1dfc0171c150ece00b8e10875b005c61a43a1802e38621cfc0171c010e7600b8dec8737005c68a4399802e36121c7c0171ac90e3600b8d48870f005c6ae40ad802e02b21c2c01719890e0e00b8c1086f7005c6aa420f802e083a1bcc0171bb90dde00b8ba686eb005c6d54365802e0f7a1afc01718610d4e00b8db08697005c70d4347802e37aa1a2c0171a2d0d0e00b8dae8667005c6bf432b802e31ba165c01717e10b0600b8c4c855b005c6af42a9802e32c2150c017190d0a7600b8ccc852f005c6bc4295802e3012146c01718bd09fe00b8c2284af005c64c423d802e3252113c0171909087600b8c3e8437005c1ec41fb802e335a0fbc0171ad507d600b8bfa83b7005c63e41cd802e30a20d6c0171bc906a600b8e1c833f005c61b4173855a079202ac01700a9059e00c83b082bb005c68740b3802e079405984570e65053600b82db0996083a00cc01903f5051e00b86f6814708140514137802e0dec65740fb9542023c50940f5802e388a026c0170099039e00b8de881c700142cc896681b3005c11e40b3802e1ca204cc26506720b32041c4d901c501a61c282c08057005c03480b3011e0264171802b02ba478435f80e71c3d00ae00b806901660264171802b01060a5c2de8419042215c437280d901d60d2c1cf822681b3005c10e86030c020e846db8c5f01860f6a04cc017011e00ac059806901060a5c2b886e5119206a412a83a705524a4c391809907aa208c63f4099802e47840c2817b034a0eac22a91b68107005c2b886e502f20b6c20c85bd079203d41ef83d90e2a0c240e5835306d6155c12b4069805615c419c80830132005c4bf86e508320bac17492e50aae154c220806905c1026600b808f0132020c101833900560a5417582e925ca154c362806901b2478435f90b481b315c403285ae8133005c0418339016600ac047864b013206a412a83a705d649ec2fd92e523c212ac63a8e1b0186069c8174099805615c400b83390dca10641cf4083802e0ce4059802b0ae21b940418099015a4a4c14683c900e610643a181cb039a1d2c2ab81f48133051c0b580d88107005c19c80b3005615c40478083015a1054132809901f647846cc8e1f054e31d207dc017067202cc04180ad04ca00ac2b8841501320d2c0fb80d98672099413381ac8133005c0ff86e524361afc300837906ea086c14c829d0131020e1ce80170166023c06c91e118ea030c04140d9805603642638c7e81b30ce401583ab0596059c05980170ae21b9420c85bd01420f7c1ec818d0466020409b81b324ae05cc13f40b3802e00ac3728c7f099603ec06c87af075a0a8405940fb802e00ac2b886e5077e023c19c8419073e0d7a06cc017005631fc26580fa805700ac04786e501b215142b48837002e06ec0cf80c3029a31343b183b301661dec41d804325ba11220cfcecb07d50366015808f01b20fac0cf8f8f12e5036600b802b0dca106494280d8833f005c2d383eb0cba07947a284cb098e1a3462691bb071e06a499b40d9802e030c0ef808f15d63e4c62683e301b245e401b8c7d180a0374200404b802e0d1c0e4841b0dca1454743888506661f14025402b802e023c372802b068226c406181db033e31342b483be862b3ccc1c5808f1e72251217dc0170e6906de00b81b682c7153c0b142dd802e385215ec0171a2107a600b81e8853f005c382429d831a1e240d940af802e02ba136c01701f506760ce8d3883d736bc23d8db4839f07ac0e742558c960d920f7c3430381067669a868519e105f613583cc81cf36dc1568c7481c3039c34380e081cf38343428dae816331c414f8db08147) (ReplayFast.packedGroup 6 0x3d2018c10f0581008e0778129075212fc26581e5099202cc17582bb004600fc098805506be102420283a108060aa4018918b0bd21df43b9821306b20d6c1bc90331d0102ce22580b30549066e26581e8826319dc1d6839908ae0efa08ac295057a120c1ea4113822604541a181110519045608a8304822709fc6038113059504160988105005504ae095819a81ef03dc17a819b90a600aa0cbc1eb053d062e1a1867b0765061e0928295009a05640f4819082b322941c2824d047e0af4755829c81bf07d4150823f044d036e1c2824b057903161a1835308fe0f62042c625057901e60a1821702cd01ce23081dc80b70214008404b88de0042015c0730096031402d83eb01be069c0cd820903960a040cb8f4500561a342b4876f06aa1da480680db02b101ce025805b03fa050c31382151a01016e02581a70336031406f8209030e072c0dd857100e600ac02d81fd0c4e106412c83950676169c3e584f1237a20744128e790f4a20440f083a301b608bc183831106263c4a039c04b032d016e02581a7033603142b8819712fe1b940e5802b07561bf40658419066d012e02d82fb00063ba4169804b0d19016e03983eb00b6023c77f894506a21eca039c08f1e660b4c0c380731df2251202dc8290f82016c346804b1e2e0b4a02dc8290f821474212842b00b60ff4169405b811e0c6412c881f1dde20747818435076e251436b805b0df501ce194834e8097023c426804b05f6200c1f5818b058a0c52025c1c9011e213420b8f3307d6012c4a2807300f2006a039c56900e607a2025cf330ad2012a1a8c80305f6023c42681930ad2012c1a7c08f000624ca1a0c56f00210ce62d28010866b0bf417882da863f079c0478a08813309dc0a140198032026218ac019062900ae00c802a811700640454045803201120d3c019034d065e00c819681bf006406f40c5803203120e0c01903810c5e00c83e881cb0064072409f8032027a03fc01900fd0bee00c838a85a700641a042b38032191a14dc01923c10a2600c83ae8503006442f427d803222ca12bc019067108b600c887e841300644a741fd803225720f9c019148107be00c89ea83cf006454041df803227ba0eac0191469074600c89de8397006449e41bd803226820dcc0191489066e00c8972831f0064502418380322a0a0c0c01914e905de00c8a6a82df00644d8414380320ed207ec019083d03e600c923d001608ac905836b0286060a077c7fd04fa0132074c349099a0842048c0910021037617d84a90021028e2e381ff0bb21aec05140d3803228e40478af880fb3e4c008405d80ba01f2066c0191fca01767c9805c814f13cc0ae407d8032143203cc33b0301017e2b18e371cce0b4a02ec01900fa017400885630c4a227421f8a4109e6017c0c5849923d218bc7ab80791e1d017e00c807d00ba10fc520841d0022268402f80df01de07cc0f883b90aae1d3202fc01900fa01744d0843f1482029c008405d80be004402e80c185020012043c6290579017602f86dd002201742b186250032166c48d889f0f9607ba02ec56900fa017c043805d0b3606f4060901701a5017600c8f5901be15a42cd81bd0022158c31284f900ba27ac7e487d30eba3bbc41f86a72551017627e805d180d021e00c807d1eb2037c00880750ac621fc0ee805f0b36021c86b8420817718941ee407d8022158c02f807d264e1b4a03ec6250021017e00c80110c3e0ca41c5805f146a01f481689de80fb00642cd807d087e2be203ec0190022189427c818b11de158c24c91e905662bec365896700f320940a28e65251e116202fc0190652023c44c80110ac6187c1c5841d087e28e427a8469205a267c80292f3031e164407c83230c4a3f1c05d86570cba114c19e84d4802300440018019051201e4008808f149610fc02f4079803201e400880030512075402f40798022023c51b83fb0032004404786f90e323b740ee8a4880b70c8c33d88870d19004603e801100f203a2008c01900b6004453f8a3f12022b8c0b7841d003a0edc3588edf15ee030419a8b0d03fa27a203ec01900fa261c02d801114fe28fc0668af71e6609644f48435161e08b481b8ae3161a15a49178aab072605dc1dd40cd803228fc0de8faf13d23b2c06083bd25f22c3203ed1130032004453f917315ee03bc38c841d115607cc07483b1069e3b54571405b8032004453f805b22262a5c104405b803228fc4c380c3002229fc32e81e50792016c571800121d21ac421f840103a2132c1fc405b803228fc32e81e500f227a407480cd00b62c342b4817680f300640088a7f147e24042b88f3301fa1f2c57b926106a1004600c8a3f0376004479e8b0e8023006403c8a3f00222bdc77a88750f962b8a008c019147e01e48b889870ae2077c37284190056004400d825906ca16340e5819b15c645b48e686b125ce1b2412b80dd00f9066e00c8419003628fc48087cb064a498431b8d0106de34ca074c01900f229fc4f48019147e24040438f451619021e00c85690afa1c6203cc01913d228fc0dd859b26aa2c3403c86a701d211b203cc019147e27a40cd8af726aa2c342b48f8f15c624047f68b0f08320d543b78eb7241e1da441a8145201a4a2c02980db0462021c1b68078833700644f48a3f231a14dc58641819e02060414d40fb842e087c171405f8032))) (q (q (ReplayFast.packedGroup 6 0xd8c03c80f90122164456880fe80b300ec03381a300b20272055c389035601e2033c5f721e618d2019c789013900ae0688263005608ec01982f50156019c0f140338056034411d812b00d2078c033803280570464068802b041e08ec755402b8642034411d82f50c22464c015814f015d00ae083802a81a3046406d804183c608ec02080d1021222942fe819102e60bd40be812a832308ec161803282130344020870306020bdc0df40d181a20462020c11903c608ec1b58067032200ec11292270081019e1b581c10f8d01060f1836b047601040bc825900cd010611d81e306d60464020822b0b7e04240e081918322093c1be41c18b8616fc1c84191999e090c6044109823208ec8c980d1853a091415e40ab85fe06fa019c1bf05fe076c0df830102e604640e0829502560424127824901a200ac0198cdb197e064466a40338156078c15e839b070a461430884c90bee48f443187870c6a1f2401941c184c60af4180867f073506fe1e3821b01a5064630885f7247a19640a18635032106de0418338834f0afc273419b85e205e207aceb50fb24c12077c4610b59034e06980f5030239ea069c19b00ba0cfc07786af01a6000c0ea40d3a62a034a0cdc18101eb034c07a819b1e8a0cfa0cdc0d3033640b4098419b81a615a48e28ea51e4103d60ea832301a640b41a080d30ace25b421586af0f7a1dbc19f40d381ea066c04184fd01a6069c06680ee834f03d40388196833731fc07a41998f12156404d812c832f060463f4191805202440d741018202494204dc1010135025e080809681ff040407f418b82022af2099c10104ad00ae099802a8127024c0154091812200aa06ac0d50055061e0c8802a830314240154121824200aa092c1250055049e093802a8113022401540f381e600aa0bbc32f0055047608e802a81a3034401540c9854e032209ec359027905ce0cb81d2814310cc05041598bee3bca04dc4790135055623c8464829f11e431b4011895a00420a3c4a7002104c622d8010825f117c008412d89260042049c093002104a631680108247125c008411f8946004208ac49f002104462508010821f1274008410b88e60042081c4710021008e011816e81eb0744047899e81df0f0c0c040e783de023c4d240e187de077a06fc277247102ce0478177029e05ba057c0110a1600aa052c08f0f961ac40e0407380e60012041c505002101ee07081e480db01b402ac12f005501461a98173081d013e1c48006804f0a4401340359f2615a41429242805315cc0084027841e17242ea85d1053e0c9a011c08f132d00660c58d28800f00640598007004620040cd80dc804702cc01382ef0045009e01180b305ca009a011c007003200a401180dc805302cc027825704e6078a013c295004e0064059802901ba013c12b827304ba00d2027c007021e02ca014c1e90996001a013c38f055600641c38383000e02cc01384cb01b9009e01384cb0559009e014838d0902009c113811f04ae09cc1bd4027809e02ac08580830e761cbc03d823b02b1001e003814705820a540578007004e089c081802b0166014402a865706260a0c158878f101a0cbc0d3804c80ab01443258019074e0372013c02700aa013201ac0e707be0e7401a829680ab03bc02a80af05820a540aa802a80ab044405782c1052a006405980550056095c0c3810304e6096c1508457047901560988027822202bc16082950032001c01380b3047608fc105825705ca0bac223805501be0f341cc80a5022a03d419941158a0e49d2088c2c1000e10da057c2c1052a006400380b305d20bb4057812304ae0454151812902220f6a08ac3870822044622b844104e60662057c00700a202cc17482c1052a006406e84310be20444037c02b065e0f943194051815e001e00c80b3000e014403780dc800f02cc08a80070032095c134845080a313c40598313040e07a432b8115056a1e3c4068295000e10b4028801907e200a40808123043a06dc2078483048e01ec3968e8b23061a3a08ac0b300320a540038115025a09a40378256825b006405980dd025a095c1328297068e115c1ef412d8202048c1f1823d0e260a8208ac295000e04b408a829d02060b5415e411580320452096c295020600ac09681b7816609a418e412d852a040c096802a834f13c428383ed0021061e015810305d20f8a098c1a7016501be134863700de142c2b78ea8800f001c0f440f5890211d404140078166094c2fe8229000e006407a80b304a6095c0268507002218a428f82bc81eb466c06e401980320b0407a8019016604c401582e9087103d607a81e5054e1a5200cc019016604c4264804301ea0aec01582a50482042c1bf840c803302cc098801903c504c6059810f016604c407a80ae821f0cbc0c340f5899a03d40a380b3021e04c61978370821f133401584c7087903d608784cd01660ba4263845b002204c407a802a8263043c22d80b305ca0cbc1b881b6821f1334059810f00223a1426384c102620ba417280f500560cbc0dbc04d0c6e015207ac4f9180e03d427c83c0834f0cbc0264131802210c42268485074a071c227412983ee0a8c216410f898e1334731843d005503d60858103065503be19780b3816607a426681e90166132c0f483e501ba07a42d3856f24ad02ce0df81d3119206da01fc2dd0d02) (ReplayFast.packedGroup 6 0x9dc03f80b3262603f428a82990f121e5415c801c816709dc03f803d0a2a3c9c07e82990f12008405980a782be029a059c13f21e6102a012c049015200440138037099a130c12c82f901da13ac13b802500ff1494293809e804b04c4074803d0a2a03f406a82990f120cf4080818921e60092039c049002201e403f807280f3010c01e82db05ea01b2039c073040201240548011004e013411a823301d6146403c80b5006e0a3c164802101da0984059813b0ed502d6008804905b60bd4036825f035902ce04f840b026e057c042407f85e600da03cc0110d461a6c1ae808502f609841ba839f0cfe0fca039c201009202a4008802707ea01e40268235015601cc07883b680f301e411a804c80f30fd410080490152004401380eb01560134119807f04b2086c078834d00f20b6a055c299080d02a62fd85f501d9024615e809103c9029e11080848093012404140a581ee0b6a04fc25102fe021204bc14f06bd012606d8011043e0e5a008c0110092059c0f140178526005c34486810741024633b839a811f15642ca83d10e1a023a032c10701a901260088603009200a4744841500fa05543128c7f098e132425d80911ed6021435881970b52118400e859500ca063401a8d3280cb07fc03280b5017210e4133817881231894301909f1a820af2025d0f31a810046008804b042e050a025c07d042e053c10b804d0c520d1a00cc143068d00460088603009200a410b819700fa055404d8097031a3dca008c603009200a410b8197009a0c8400c82150096020c04880110216154c10b804d0c4e027c11c80a4813f085c0ff809f064e03ac25b84d3059a0d4a052c1ff0366208419e8021059e3a0a025c04d0c06012401480a68033085c02681970c060124014841503fe029416b82cd099202a4025860303fe129416c80188097164c048801101da0a1c02586a8815313e46d040a5842e01340cb8603009200a405280a782aa01dc04b81cc814b065c0418e8f059e044a04fd20b0d49025e905923d1e4d025614c8460811f1a7c1e5400180020322042c001062d01ce00082b280e300040f9405f800206f202ec001031d014e1a0856902a900a6014856d02a9009626f8558803700040dc81ed03e50016217834a8003000401286bf011e0a6c1a24001800a0094000805300ba11b4106869d0035017603e86250ad2017414282bc80bb0174042807c8037106400d405d80fa14540128001003a014c7de85690386053c6a090f3213e04e48a081a102d1014e0698053016e3904054405381a61b742cd86250ac6014c04a927a80a7009406985690a2a02146a090f30b96427c1068145027245040528d3c8003009400040058b36009432e81e50792014c02e8197016606ec02f88390ec2075c0a2809f041a001202fc053032e009432e81e5079243a4000801d0b36023c966928b01a60a6c2b4841906e5014e32e800700d6030c03e831b09f2189408d87472581009605380530186001c035807d0636197427c81e5004a046439f86a702661a440a2809680a701f405e821f017a085c02f856901a2029c047805302d605b411685a9004e01c455d91bb0d6e1ae423082790532007c080407180be39ec05e8217072d014e039807100be11b48e286b70ad2014c05e85150756056c05540bd814e013403b805f017a05ac06040bd809a017c2b191c508a602f4053407380be15a428a80d1014e01cc047816f04fa104c163816b08a6014c2b180ab009a02f695d82d08157085c10f83ab004e057c07590ff21e6062409a835680bf01cc068808f015605bc02f804d0756087c10b818301be051405e40df80e6023c13e87e91326039419280d2817b052c0a9827b0e05017e05383210c5201dc27c808f00e602ac0c1859920fe1abc4078ee50d26114c32b8fe100be079a055c0db017a0514002821700e20eac0a980aa817b0014357862501c502ae35780fb017a0f3c055407181a2029c057808f00e213f40f740db809a18ac0a782bc81a301f481680a68183062c14a40a78302029a050c4190141029e2d38547018239ec002807d032e029c3578073011e079c98a81ee818303cc72f407380e601760c0805c804b001c061831b251601ac01240b7826246ea054c131238901ce03e80cd011e017427e8073205a07ba039c0a9019a01f423080730c4a0774357855d01c620740a8907501c102a603e805d0152107419485a301a6189406087c50f7e126410285cf040635040fc40af8b4e057427c834081570e4c069409784e205fa048c103002101e602182e080d30cc4033ceaf01fd00c608c8031052900de10784cd05b500b6026802b823200b40158243053900b60168037041e0a54068823b0dd648e400cc019088a33b43438d36806f034411d814f00ce00dc14a80d10642049c11d8e9d012201e201bc23b00ce0a5401b80d10be22d9467080df19ce01a408f86330c1a43cc04887890346025a048c091028501a603380d10be20a5411d802d005613e431a811d0c15019e08c80d104760c840338e9d064201a403cccff1a0901a614a802d00560484185406781a20a5401682db047605cc0a7809100f100b6016829500560a741218118805b00b40158442805b00b40f1405982c206240d8402d81a24c241c4803b047601a42fb8159005a02ac02c81230222041402b810d016e)) (q (ReplayFast.packedGroup 6 0xc02f8071022e39944128fd68007087c1a48323205a004c0018499004500160008007002a021435881c30ae2020c27e80d7019e003c008821f1f5e1184066801d06060024002800a8013000400380830c4a005404286b1002213c427e8faf08c21b344128e65019a087c2b1819301ae033c03580811f9203fc0068ef50011002e31281af036a002c02283231b9900561d580010ae2132c00380d7019e01640658021043e0d22009c0e10c42039a007c0070091002600c80d2800b13f4015861d000e000402684cb0692035c067804900220014230849900160c8c004400b80e201740b2805f017e20dc2f088d9008a05a2004c011000e0004265802b009a13f400280d70692118424c85a3019e000c22483770876008c03380ff0aae42240098a5f006a3f8a002c00b1f5e017c03a819e80030004003800506ce020c00483670022003c17482e30bee1c0a007c179015a087c2fb8223009a01dc314802706bd002617e819a8003001c0028367000202b417180491f0213c400884fd09aa12c400485f32376003c173825901a60fdc0a4400f80e220dc287859705ce09640f880d30116017436e82ae8013001c002836700020b8c05682eb01210006002800700920d9c10c804d0bee010415b83d5058207940fd802f000100160048005000e004410f8030801b039c066831e8013020c0268629002201dc04b80058106004400280091f5e062a004c005004a001c32b84fd0106004410f82110c4a3ebc01f80850776034c36e800900170c8c0ba400980be01c400d9061065a0172002c007004a0da404185a3000a10540058009011a087c1088625001e0eac02c800c801f195c021400d88460762004c0090099002e00a80950f11002627880830c52195c00883210d26109c4074005800e0da404180110316003404a801f000a153428c8327046a186c1188460800b020c008818b0b46001c1b4800d012a00a401d8017043e053440c80390016002400f865700d613c42308625005a0014042818507ae208c0a0841d00c619943458fc5102a1abc07a800e805b020c312800706d2195c27e84f10d4e48242f28fc50dc2125433288230ab2073c031401f800e020c008818b043e00342d1826f04ee0534147801f07a6350401488190bc9009604180252472021c0264025800e00cc012802d011a02040198571000e012426a84b7213213f410f821105c600841358217031206c404a87030c26055a016c0830022062c019800d000e012426a84b70b1200b42d180950052087c22e403384de09d4171402d8316009610f819c801b00540068100802f001c12c821f0299001e0038033071207a432b8025005a005a019c1e9004a00cc145802d8c4a020a012c1e90cae0c4c2788fcb0105005e008831b002e132c6e4401984b2028420c9134802f02c446480508023060401680d5006e009400b801901ba015400883348033009401b8197007a024c00c403d80d6005c31280bb03521184339902701cd00b601b802500f6005c1f385fb00fa189401e802d0ce6118201ec0c501760c640384037832e00940bb8019809a189c00c402d83520096012802d04de0852016c037004a004401686570c3a00f410b8043810a00fe3588e42807b177c0a7860f0682051a012c197006e061c06a8211005a0da42f882db051e009404c803f012a065c00f8e7b1ff217946a08092803f027c09e8039010a00f400f82de807f065c81f81b7029e350404482770bca00f60b8809e804b00dc06a818705b600b410883690be201540598335004a1f9c031803e806f00b42f8806f005a013c019c5f104aa0a7a016c033005a05dc136804f006703540c3803309ad00b601b802d024a001a01bc4d70d42001a019c01105c500a63c48100804f015c04d4025804e00940c384f900f9009e024815c804b012400880250086009c01e80790ff9009e024804301da00940088027008e00cc01484cd014900a600880250086011c0138033046e08ec02480a9006e043c014809c806f012402180a9004a08ec02385cb0022009c019804b0c2e18642ac803700220e040c48139027e1154053404b8022146c1c080368067173c11d8049015200443fe871d02c6014c30d804b0066040a029c6c701dd012e0248c7e808f01240218025047602a40088027008e1ff43d8804b028600a40d281a300a61454051816280a715640cc91c101e64b42025c0a90512050c0d2819501d203aa023c049008603b4012823b00c2464c266806c8087009411d80490152053c8cc80250022045406c4025809202a4008802700e6009418483c5061e0a3c02680650c3a016c14c80ab00c6172c30781290b16163c00e81a700860b8c32b80530016011c231804b018d014e0aa80531d5e0b7c3538e428087010c06a805300d1016e024803f88c200fc0ba404b825e17946a04025804a01cc0248011009a02d402d8515007a01240548011006e03a4098828f061a019413b807f00950196024801680b700f402480a90022009c01b916b02aa080c14780ed02c6043c096805b09820c3401081c5011d00960248011004a00dc17c806522d603b4266810480cb004401b82f900920194024801105c602cc16d4025809200440268025016b00dc17c806500d902ce16482f900d90096008802505b60964147821105c601240548027002e) (ReplayFast.packedGroup 1 0x202bc00840018002036c04140018002132c00380d7002213f404180050c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26597 : (runProg 6 (evenMask 217) (s26597,get4 s26597 0) p26597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6319 := (m.poolC false [17, 30] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h102 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s26597 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R (R Z6767 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u113 Z2557 113),(R Z7773 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z175,Z4083,Z175,Z175⟩,⟨Z1041,Z5270,Z1041,Z1041⟩,⟨Z1850,(R (R Z7062 u16 16) u80 80),Z1850,Z1850⟩,(R u56 Z2850 56)⟩,⟨⟨Z353,Z4554,Z353,Z353⟩,⟨(R u87 Z1192 87),Z5719,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u112 Z2080 112),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4852,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1346,(R Z6309 u28 28),Z1346,Z1346⟩,⟨(R u45 Z2309 45),(R Z7534 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,(R Z5093 u78 78),Z927,Z927⟩,⟨Z1625,(R Z6819 u28 28),Z1625,Z1625⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7793 u30 30) u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z193,(R Z4154 u78 78),Z193,Z193⟩,⟨Z1099,Z5363,Z1099,Z1099⟩,⟨Z1882,(R (R Z7186 u16 16) u80 80),Z1882,Z1882⟩,(R u113 Z2934 113)⟩,⟨⟨Z386,Z4734,Z386,Z386⟩,⟨(R u56 Z1220 56),Z5943,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2176,(R (R Z7374 u16 16) u80 80),Z2176,Z2176⟩,Z3324⟩,⟨⟨Z594,(R Z4911 u78 78),Z594,Z594⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z6390,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7641,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R Z5150 u78 78),Z993,Z993⟩,⟨(R Z1674 u80 80),Z6895,(R Z1674 u80 80),(R Z1674 u80 80)⟩,(R u49 Z2699 49)⟩,⟨⟨Z258,Z4231,Z258,Z258⟩,⟨Z1127,Z5455,Z1127,Z1127⟩,⟨(R u102 Z1975 102),(R (R Z7295 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z4761 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1258 27),Z6138,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u43 Z2223 43),Z7399,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3394⟩,⟨⟨(R u45 Z633 45),Z4946,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1490 u30 30),(R (R Z6565 u28 28) u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2507 113),Z7673,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,Z5213,Z1024,Z1024⟩,⟨(R u102 Z1774 102),Z6976,(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u102 Z2779 102)⟩,⟨⟨(R Z321 u23 23),Z4430,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1146,Z5607,Z1146,Z1146⟩,⟨Z2021,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2021,Z2021⟩,(R u109 Z3143 109)⟩,⟨⟨Z488,Z4793,Z488,Z488⟩,⟨Z1327,(R (R Z6237 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u43 Z2246 43),(R Z7456 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3456⟩,⟨⟨(R Z746 u16 16),Z5003,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,Z6694,Z1517,Z1517⟩,⟨(R u49 Z2525 49),(R Z7703 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R Z5066 u78 78),Z894,Z894⟩,⟨(R u27 Z1591 27),(R (R Z6774 u16 16) u80 80),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2588 49),(R Z7777 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,⟨(R Z1065 u23 23),Z5279,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1859,(R Z7098 u30 30),Z1859,Z1859⟩,(R u56 Z2859 56)⟩,⟨⟨Z359,Z4564,Z359,Z359⟩,⟨(R u87 Z1196 87),Z5742,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u112 (R u102 Z2090 102) 112),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u112 (R u102 Z2090 102) 112),(R u112 (R u102 Z2090 102) 112)⟩,Z3244⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1350,Z6319,Z1350,Z1350⟩,⟨(R u109 Z2322 109),(R Z7569 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5116 u78 78),Z932,Z932⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6839 u28 28) u30 30),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u56 Z2647 56),(R Z7826 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4167 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1107,Z5372,Z1107,Z1107⟩,⟨Z1886,Z7246,Z1886,Z1886⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z395,Z4741,Z395,Z395⟩,⟨(R u87 Z1229 87),(R Z5990 u28 28),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2197,(R (R Z7384 u16 16) u80 80),Z2197,Z2197⟩,Z3337⟩,⟨⟨Z607,(R Z4920 u78 78),Z607,Z607⟩,⟨Z1451,Z6469,Z1451,Z1451⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z7650 u28 28),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R Z5159 u78 78),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6920 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z272 u38 38),Z4252,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1131,Z5466,Z1131,Z1131⟩,⟨(R u102 Z1982 102),(R (R Z7303 u16 16) u80 80),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z465,Z4769,Z465,Z465⟩,⟨Z1286,Z6174,Z1286,Z1286⟩,⟨(R u107 Z2229 107),(R Z7414 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3412⟩,⟨⟨(R u109 Z660 109),Z4956,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1498,(R Z6586 u30 30),Z1498,Z1498⟩,⟨(R u113 Z2511 113),Z7678,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,⟨Z1028,Z5236,Z1028,Z1028⟩,⟨(R u43 Z1789 43),(R Z6996 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u56 Z2795 56)⟩,⟨⟨Z331,Z4447,Z331,Z331⟩,⟨(R u87 Z1177 87),Z5616,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2044 u111 111),(R (R Z7338 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u109 Z3151 109)⟩,⟨⟨Z500,Z4804,Z500,Z500⟩,⟨Z1334,(R (R Z6250 u16 16) u80 80),Z1334,Z1334⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z7460 u30 30) u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3463⟩,⟨⟨Z750,Z5012,Z750,Z750⟩,⟨Z1550,(R Z6710 u64 64),Z1550,Z1550⟩,⟨(R u49 Z2529 49),(R (R Z7735 u28 28) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R Z5075 u78 78),Z906,Z906⟩,⟨(R u87 Z1606 87),(R Z6784 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2605 113),(R Z7784 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,(R Z4124 u78 78),Z185,Z185⟩,⟨(R u87 Z1072 87),Z5316,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1864,(R Z7138 u30 30),Z1864,Z1864⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z366,Z4568,Z366,Z366⟩,⟨(R u87 Z1200 87),Z5768,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u107 Z556 107),Z4875,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1354,Z6342,Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R Z7598 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),(R Z5121 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1658,(R Z6851 u30 30),Z1658,Z1658⟩,⟨(R (R Z2675 u120 120) u124 124),Z7837,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4212,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u30 30),Z5389,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1890,(R Z7260 u30 30),Z1890,Z1890⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R Z403 u80 80),Z4750,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u87 Z1235 87),Z6018,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2204 u110 110),(R (R Z7389 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3372⟩,⟨⟨(R Z614 u80 80),Z4927,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1462 u91 91) u124 124),Z6526,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u49 Z2491 49),(R Z7655 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u28 28),(R Z5182 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6928 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z285,Z4288,Z285,Z285⟩,⟨Z1135,Z5480,Z1135,Z1135⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z472,Z4775,Z472,Z472⟩,⟨(R Z1302 u91 91),(R Z6198 u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2234 107),Z7429,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3433⟩,⟨⟨Z689,Z4965,Z689,Z689⟩,⟨Z1506,Z6610,Z1506,Z1506⟩,⟨(R u113 Z2515 113),Z7682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3652⟩⟩,⟨⟨⟨Z152,(R Z4052 u78 78),Z152,Z152⟩,⟨Z1032,Z5241,Z1032,Z1032⟩,⟨(R u107 Z1818 107),(R Z7004 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2831 87)⟩,⟨⟨Z335,Z4516,Z335,Z335⟩,⟨(R u87 Z1184 87),Z5632,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2049,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2049,Z2049⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4827,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1338,(R (R Z6262 u16 16) u80 80),Z1338,Z1338⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7506,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3488⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5022,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z6722 u30 30),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2549 113),(R Z7744 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5082 u78 78),Z922,Z922⟩,⟨(R u87 Z1613 87),(R Z6796 u28 28),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2617 113),(R Z7788 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R Z4146 u78 78),Z189,Z189⟩,⟨Z1093,Z5326,Z1093,Z1093⟩,⟨Z1875,(R Z7143 u30 30),Z1875,Z1875⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z378 u16 16),Z4652,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1216 56),Z5806,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4905 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1358,Z6370,Z1358,Z1358⟩,⟨(R u45 Z2336 45),(R Z7603 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u91 91),(R Z5141 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1666,(R Z6877 u64 64),Z1666,Z1666⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u65 Z237 65),Z4220,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1123,Z5433,Z1123,Z1123⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7271 u64 64),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2992⟩,⟨⟨(R u65 Z434 65),(R Z4755 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u120 120),Z6114,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2211 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3384⟩,⟨⟨Z618,Z4936,Z618,Z618⟩,⟨Z1477,(R Z6550 u28 28),Z1477,Z1477⟩,⟨(R u49 Z2499 49),(R (R Z7659 u30 30) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,Z5202,Z1019,Z1019⟩,⟨(R Z1756 u38 38),(R Z6950 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨(R Z294 u78 78),Z4344,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1141,Z5598,Z1141,Z1141⟩,⟨Z2006,(R (R Z7324 u16 16) u80 80),Z2006,Z2006⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z478,Z4784,Z478,Z478⟩,⟨Z1307,Z6222,Z1307,Z1307⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7449 u28 28),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3439⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4984,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1513,(R Z6650 u64 64),Z1513,Z1513⟩,⟨(R u113 Z2519 113),(R Z7695 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3658⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,⟨Z1036,Z5261,Z1036,Z1036⟩,⟨Z1837,(R (R Z7056 u16 16) u80 80),Z1837,Z1837⟩,(R u56 Z2843 56)⟩,⟨⟨(R u87 Z343 87),Z4530,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1188 87),Z5710,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2068 56),(R (R Z7351 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3211⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨Z1342,(R (R Z6278 u16 16) u80 80),Z1342,Z1342⟩,⟨(R u45 Z2301 45),(R (R Z7522 u28 28) u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5041,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z6736,Z1575,Z1575⟩,⟨(R u113 Z2553 113),(R Z7761 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5062 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 Z1584 27),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2558 113),(R Z7774 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z4084,Z176,Z176⟩,⟨Z1042,Z5271,Z1042,Z1042⟩,⟨Z1853,(R (R Z7066 u16 16) u80 80),Z1853,Z1853⟩,(R u56 Z2852 56)⟩,⟨⟨Z354,Z4556,Z354,Z354⟩,⟨(R u87 Z1193 87),Z5724,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u112 Z2084 112),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3238⟩,⟨⟨(R u43 Z525 43),Z4853,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1347,(R Z6310 u28 28),Z1347,Z1347⟩,⟨(R u45 Z2310 45),(R Z7535 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z928,(R Z5095 u78 78),Z928,Z928⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6820 u30 30),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2640 56),(R (R Z7795 u30 30) u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z194,(R Z4156 u78 78),Z194,Z194⟩,⟨Z1101,Z5364,Z1101,Z1101⟩,⟨Z1883,(R (R (R Z7187 u16 16) u64 64) u80 80),Z1883,Z1883⟩,(R u113 Z2937 113)⟩,⟨⟨Z389,Z4736,Z389,Z389⟩,⟨(R u56 Z1221 56),Z5962,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2178,(R (R Z7375 u16 16) u80 80),Z2178,Z2178⟩,Z3325⟩,⟨⟨Z599,(R Z4912 u78 78),Z599,Z599⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z6394,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u112 Z2478 112),(R Z7646 u28 28),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R Z5151 u78 78),Z995,Z995⟩,⟨(R Z1675 u80 80),(R Z6900 u64 64),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u49 Z2700 49)⟩,⟨⟨Z261,Z4232,Z261,Z261⟩,⟨Z1128,Z5457,Z1128,Z1128⟩,⟨(R u102 Z1976 102),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z455,(R Z4762 u78 78),Z455,Z455⟩,⟨(R u27 Z1266 27),Z6158,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7401 u28 28),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3395⟩,⟨⟨(R u45 Z634 45),Z4951,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1491 u30 30),(R Z6570 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2508 113),Z7674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5215,Z1025,Z1025⟩,⟨(R u102 Z1775 102),Z6978,(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z323 u23 23),Z4434,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1147,Z5608,Z1147,Z1147⟩,⟨Z2032,(R (R (R Z7334 u16 16) u30 30) u80 80),Z2032,Z2032⟩,(R u109 Z3145 109)⟩,⟨⟨Z489,Z4798,Z489,Z489⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z6242 u16 16) u80 80),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7457 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3458⟩,⟨⟨(R Z747 u16 16),Z5005,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R Z6698 u64 64),Z1518,Z1518⟩,⟨(R u49 Z2526 49),(R (R Z7704 u30 30) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,(R Z5067 u78 78),Z896,Z896⟩,⟨(R u87 Z1600 87),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2602 113),(R Z7779 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,Z4118,Z180,Z180⟩,⟨Z1067,Z5284,Z1067,Z1067⟩,⟨Z1861,Z7112,Z1861,Z1861⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z360,Z4565,Z360,Z360⟩,⟨(R u87 Z1197 87),Z5754,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u112 Z2093 112),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3246⟩,⟨⟨(R u107 Z545 107),Z4862,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1351,Z6330,Z1351,Z1351⟩,⟨(R u109 Z2323 109),Z7572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R Z5117 u78 78),Z933,Z933⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6843 u28 28),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u60 Z2648 60),Z7833,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4168 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z1887,(R (R Z7248 u28 28) u30 30),Z1887,Z1887⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z400 u80 80),Z4742,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u87 Z1230 87),(R Z5994 u30 30),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2201,(R (R Z7385 u16 16) u80 80),Z2201,Z2201⟩,Z3339⟩,⟨⟨Z611,Z4922,Z611,Z611⟩,⟨Z1453,(R Z6494 u28 28),Z1453,Z1453⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z7652 u30 30),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3578⟩⟩,⟨⟨⟨Z87,Z3974,Z87,Z87⟩,⟨Z1002,(R Z5164 u78 78),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z276,Z4270,Z276,Z276⟩,⟨Z1132,Z5467,Z1132,Z1132⟩,⟨(R u102 Z1985 102),(R (R Z7305 u16 16) u80 80),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z466,Z4771,Z466,Z466⟩,⟨Z1287,Z6178,Z1287,Z1287⟩,⟨(R u107 Z2230 107),(R Z7424 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3415⟩,⟨⟨(R u109 Z663 109),Z4957,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,(R Z6590 u30 30),Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z7679,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,⟨Z1029,Z5237,Z1029,Z1029⟩,⟨(R u43 Z1792 43),(R Z6997 u28 28),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2827⟩,⟨⟨(R u87 Z332 87),Z4466,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1178 87),Z5618,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2046 u111 111),(R (R Z7339 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z3153 u126 126)⟩,⟨⟨Z501,Z4806,Z501,Z501⟩,⟨Z1335,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1335,Z1335⟩,⟨(R u107 Z2270 107),(R Z7492 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3464⟩,⟨⟨Z762,Z5014,Z762,Z762⟩,⟨Z1556,Z6713,Z1556,Z1556⟩,⟨(R u49 Z2530 49),(R (R Z7736 u28 28) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5077 u78 78),Z907,Z907⟩,⟨(R u87 Z1607 87),Z6786,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2613 113),(R Z7785 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,(R Z4126 u78 78),Z186,Z186⟩,⟨Z1076,Z5317,Z1076,Z1076⟩,⟨Z1867,(R Z7139 u30 30),Z1867,Z1867⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z369,Z4586,Z369,Z369⟩,⟨Z1201,Z5773,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z3262 u111 111)⟩,⟨⟨Z565,Z4883,Z565,Z565⟩,⟨Z1355,Z6358,Z1355,Z1355⟩,⟨(R u109 Z2327 109),(R Z7599 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),(R Z5126 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1660,(R Z6852 u30 30),Z1660,Z1660⟩,⟨(R (R Z2676 u120 120) u124 124),Z7843,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4214,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u30 30),Z5402,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 Z1904 45),(R Z7263 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z404 u80 80),(R Z4751 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1238,(R Z6066 u30 30),Z1238,Z1238⟩,⟨Z2205,(R (R Z7390 u16 16) u80 80),Z2205,Z2205⟩,Z3375⟩,⟨⟨Z615,Z4928,Z615,Z615⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z6534 u28 28) u30 30),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u49 Z2492 49),(R Z7656 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z5193,Z1016,Z1016⟩,⟨Z1731,(R (R Z6930 u16 16) u80 80),Z1731,Z1731⟩,(R u113 Z2725 113)⟩,⟨⟨(R u102 Z286 102),Z4291,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1136,Z5488,Z1136,Z1136⟩,⟨(R (R u102 Z1993 102) u110 110),(R (R Z7320 u16 16) u80 80),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z475,Z4777,Z475,Z475⟩,⟨(R Z1304 u91 91),Z6202,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2238 107),Z7442,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3434⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4980,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1507,Z6614,Z1507,Z1507⟩,⟨(R u113 Z2516 113),(R Z7687 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3653⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,⟨Z1033,Z5246,Z1033,Z1033⟩,⟨(R u107 Z1819 107),(R Z7005 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z336 87),Z4518,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),Z5637,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2055 56),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨(R Z508 u78 78),Z4828,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1339,(R (R Z6269 u16 16) u80 80),Z1339,Z1339⟩,⟨(R u107 Z2277 107),Z7507,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3489⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5023,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1571 u78 78) u126 126),Z6724,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2550 113),(R Z7746 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,(R Z5087 u78 78),Z923,Z923⟩,⟨Z1614,(R Z6797 u30 30),Z1614,Z1614⟩,⟨Z2626,(R Z7789 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z190,(R Z4148 u78 78),Z190,Z190⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨Z1876,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1876,Z1876⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z379 u16 16),Z4672,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),Z5842,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7371 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3317⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4906 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1359,Z6374,Z1359,Z1359⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7604 u30 30) u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5142 u78 78),Z989,Z989⟩,⟨Z1669,(R (R Z6885 u16 16) u80 80),Z1669,Z1669⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z239 65),Z4228,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,Z5434,Z1124,Z1124⟩,⟨(R u102 Z1970 102),(R Z7286 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z4757 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,Z6126,Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R (R Z7395 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3385⟩,⟨⟨(R u45 Z622 45),Z4937,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1483,(R Z6554 u28 28),Z1483,Z1483⟩,⟨(R u49 Z2500 49),Z7661,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1020,Z5207,Z1020,Z1020⟩,⟨(R u102 Z1768 102),(R Z6962 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z300,Z4347,Z300,Z300⟩,⟨Z1142,Z5599,Z1142,Z1142⟩,⟨Z2017,(R (R Z7327 u16 16) u80 80),Z2017,Z2017⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z480,Z4788,Z480,Z480⟩,⟨Z1315,Z6226,Z1315,Z1315⟩,⟨Z2242,(R Z7453 u30 30),Z2242,Z2242⟩,Z3451⟩,⟨⟨(R Z696 u30 30),Z4985,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1514,Z6677,Z1514,Z1514⟩,⟨(R u113 Z2520 113),(R Z7697 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3660⟩⟩,⟨⟨⟨Z164,Z4080,Z164,Z164⟩,⟨Z1037,Z5262,Z1037,Z1037⟩,⟨Z1838,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1838,Z1838⟩,(R u56 Z2844 56)⟩,⟨⟨(R u87 Z345 87),Z4532,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),Z5711,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z2076 102),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4837,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1343,(R (R Z6282 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u45 Z2306 45),(R Z7526 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5046,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,(R Z6739 u30 30),Z1576,Z1576⟩,⟨(R u113 Z2554 113),(R Z7763 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u27 Z1585 27),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨Z2575,(R (R Z7775 u30 30) u64 64),Z2575,Z2575⟩⟩,⟨⟨Z177,Z4088,Z177,Z177⟩,⟨(R Z1063 u23 23),Z5276,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1856,(R Z7073 u30 30),Z1856,Z1856⟩,(R u56 Z2853 56)⟩,⟨⟨Z356,Z4562,Z356,Z356⟩,⟨(R u87 Z1194 87),Z5732,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u112 (R u102 Z2086 102) 112),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,Z3241⟩,⟨⟨(R u43 Z530 43),Z4858,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1348,(R Z6314 u30 30),Z1348,Z1348⟩,⟨(R u45 Z2311 45),(R Z7536 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R Z5096 u78 78),Z930,Z930⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6824,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7796 u30 30) u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4164 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1102,Z5366,Z1102,Z1102⟩,⟨Z1884,Z7225,Z1884,Z1884⟩,Z2942⟩,⟨⟨Z391,Z4738,Z391,Z391⟩,⟨(R Z1222 u23 23),Z5970,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2195,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2195,Z2195⟩,Z3327⟩,⟨⟨Z605,(R Z4914 u78 78),Z605,Z605⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R Z6398 u64 64),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z7647 u28 28),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨(R Z1676 u80 80),(R (R Z6917 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,(R u113 Z2708 113)⟩,⟨⟨Z268,Z4249,Z268,Z268⟩,⟨Z1129,Z5463,Z1129,Z1129⟩,⟨(R u102 Z1979 102),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u107 Z3037 107)⟩,⟨⟨Z459,(R Z4767 u78 78),Z459,Z459⟩,⟨(R u27 Z1267 27),Z6162,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2226 107),(R Z7402 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3397⟩,⟨⟨(R u109 Z657 109),Z4953,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1494,(R Z6574 u30 30),Z1494,Z1494⟩,⟨(R u113 Z2509 113),Z7675,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,Z5216,Z1026,Z1026⟩,⟨Z1781,(R Z6981 u64 64),Z1781,Z1781⟩,Z2787⟩,⟨⟨Z328,Z4444,Z328,Z328⟩,⟨(R u87 Z1175 87),Z5610,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2041,(R (R Z7335 u16 16) u80 80),Z2041,Z2041⟩,(R u109 Z3147 109)⟩,⟨⟨Z495,Z4802,Z495,Z495⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z6246 u16 16) u80 80),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2251 43),(R Z7458 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3460⟩,⟨⟨(R Z748 u16 16),Z5006,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1546,Z6702,Z1546,Z1546⟩,⟨(R u49 Z2527 49),(R (R Z7733 u28 28) u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z5072 u78 78),Z904,Z904⟩,⟨Z1601,Z6779,Z1601,Z1601⟩,⟨(R u113 Z2603 113),(R Z7782 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,Z4120,Z181,Z181⟩,⟨(R u87 Z1070 87),Z5292,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1862,(R Z7117 u64 64),Z1862,Z1862⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z363,Z4566,Z363,Z363⟩,⟨(R u87 Z1198 87),Z5755,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2102,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2102,Z2102⟩,Z3250⟩,⟨⟨(R u107 Z547 107),Z4867,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1352,Z6334,Z1352,Z1352⟩,⟨(R u109 Z2324 109),(R (R Z7588 u28 28) u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5118 u78 78),Z934,Z934⟩,⟨Z1652,(R Z6849 u30 30),Z1652,Z1652⟩,⟨Z2664,Z7834,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),(R Z4186 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z5376,Z1111,Z1111⟩,⟨Z1888,(R Z7255 u28 28),Z1888,Z1888⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R Z401 u80 80),Z4744,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u87 Z1232 87),Z6002,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2202 u110 110),(R (R Z7386 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3351⟩,⟨⟨(R Z612 u80 80),Z4924,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,(R Z6498 u30 30),Z1456,Z1456⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7653 u30 30),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3579⟩⟩,⟨⟨⟨Z88,(R Z3978 u78 78),Z88,Z88⟩,⟨Z1005,(R Z5172 u78 78),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u102 Z277 102),Z4272,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1133,Z5474,Z1133,Z1133⟩,⟨(R u102 Z1988 102),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z470,Z4773,Z470,Z470⟩,⟨Z1299,Z6190,Z1299,Z1299⟩,⟨(R u107 Z2232 107),(R Z7425 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3417⟩,⟨⟨(R u109 Z664 109),Z4959,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1501,(R Z6594 u30 30),Z1501,Z1501⟩,⟨(R u113 Z2513 113),Z7680,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,⟨Z1030,Z5238,Z1030,Z1030⟩,⟨Z1807,(R Z7002 u30 30),Z1807,Z1807⟩,(R u87 Z2828 87)⟩,⟨⟨Z333,Z4468,Z333,Z333⟩,⟨(R u87 Z1180 87),Z5619,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2047 u111 111),(R (R Z7340 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z505,Z4807,Z505,Z505⟩,⟨Z1336,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1336,Z1336⟩,⟨(R u107 Z2272 107),(R Z7502 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3465⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5015,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z6715 u16 16) u80 80),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u49 Z2531 49),(R (R Z7738 u28 28) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5078 u78 78),Z908,Z908⟩,⟨Z1608,Z6788,Z1608,Z1608⟩,⟨(R u113 Z2614 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z187,(R Z4130 u78 78),Z187,Z187⟩,⟨(R u87 Z1082 87),Z5320,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1870,(R Z7140 u30 30),Z1870,Z1870⟩,(R u49 Z2902 49)⟩,⟨⟨Z372,Z4600,Z372,Z372⟩,⟨(R u56 Z1214 56),Z5778,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4893,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1356,(R Z6362 u28 28),Z1356,Z1356⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7600 u30 30),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),(R Z5138 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1662,(R Z6853 u30 30),Z1662,Z1662⟩,⟨(R Z2677 u120 120),(R Z7848 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4216,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1121 u30 30),Z5407,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7264 u30 30) u64 64),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z405 u80 80),(R Z4752 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1239,Z6102,Z1239,Z1239⟩,⟨(R Z2206 u110 110),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3378⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6538 u28 28),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u49 Z2493 49),(R Z7657 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1017,Z5197,Z1017,Z1017⟩,⟨(R Z1754 u38 38),(R Z6937 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2731⟩,⟨⟨(R u102 Z289 102),Z4318,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1139,Z5493,Z1139,Z1139⟩,⟨(R (R u102 Z1994 102) u110 110),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z476,Z4778,Z476,Z476⟩,⟨Z1305,Z6206,Z1305,Z1305⟩,⟨(R u107 Z2239 107),(R (R Z7444 u28 28) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3436⟩,⟨⟨(R Z693 u16 16),Z4981,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1509,Z6618,Z1509,Z1509⟩,⟨(R u113 Z2517 113),(R (R Z7688 u28 28) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3654⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,⟨Z1034,Z5258,Z1034,Z1034⟩,⟨(R u107 Z1828 107),(R Z7007 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u87 Z340 87),Z4520,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),Z5642,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2056,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2056,Z2056⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨(R Z510 u78 78),Z4829,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1340,(R (R Z6273 u16 16) u80 80),Z1340,Z1340⟩,⟨(R u45 Z2299 45),Z7508,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491⟩,⟨⟨(R Z776 u111 111),Z5028,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1572,(R Z6730 u64 64),Z1572,Z1572⟩,⟨(R u113 Z2551 113),(R Z7757 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z5091 u78 78),Z924,Z924⟩,⟨(R u87 Z1618 87),Z6801,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2628,(R (R Z7790 u30 30) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z191,(R Z4150 u78 78),Z191,Z191⟩,⟨Z1096,Z5343,Z1096,Z1096⟩,⟨Z1878,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1878,Z1878⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨Z1218,Z5899,Z1218,Z1218⟩,⟨Z2155,(R (R Z7372 u16 16) u80 80),Z2155,Z2155⟩,Z3321⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4908 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u27 Z1371 27),Z6382,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7637,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R Z5147 u78 78),Z990,Z990⟩,⟨(R Z1672 u80 80),Z6889,(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u49 Z2688 49)⟩,⟨⟨Z247,Z4229,Z247,Z247⟩,⟨Z1125,Z5437,Z1125,Z1125⟩,⟨(R u102 Z1972 102),(R Z7292 u64 64),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4758 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1255 27),(R Z6130 u28 28),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2214 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3392⟩,⟨⟨(R u45 Z628 45),Z4941,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1484,(R Z6558 u28 28),Z1484,Z1484⟩,⟨(R u49 Z2505 49),Z7663,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,Z5209,Z1022,Z1022⟩,⟨(R u102 Z1769 102),(R Z6972 u28 28),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z309,Z4426,Z309,Z309⟩,⟨Z1143,Z5601,Z1143,Z1143⟩,⟨Z2018,(R (R Z7328 u16 16) u80 80),Z2018,Z2018⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z483,Z4789,Z483,Z483⟩,⟨Z1316,(R Z6230 u64 64),Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z7454 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3452⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4990,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1515,Z6678,Z1515,Z1515⟩,⟨(R u113 Z2521 113),(R Z7700 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,⟨Z1038,Z5267,Z1038,Z1038⟩,⟨Z1841,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1841,Z1841⟩,(R u56 Z2846 56)⟩,⟨⟨(R u87 Z346 87),Z4550,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),Z5716,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u112 (R u102 Z2077 102) 112),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4849,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1344,Z6294,Z1344,Z1344⟩,⟨(R u45 Z2307 45),(R Z7532 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u27 Z1578 27),(R Z6747 u64 64),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2555 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z5064 u78 78),Z883,Z883⟩,⟨Z1588,(R (R Z6773 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u49 Z2579 49),(R Z7776 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4096,Z178,Z178⟩,⟨(R Z1064 u23 23),Z5278,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1858,(R Z7086 u30 30),Z1858,Z1858⟩,(R u56 Z2856 56)⟩,⟨⟨Z357,Z4563,Z357,Z357⟩,⟨(R u87 Z1195 87),Z5737,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u102 Z2088 102),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3242⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4859,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1349,Z6318,Z1349,Z1349⟩,⟨(R u45 Z2312 45),(R Z7537 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R Z5101 u78 78),Z931,Z931⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6828 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7817 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4166 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,Z5367,Z1105,Z1105⟩,⟨Z1885,Z7236,Z1885,Z1885⟩,Z2946⟩,⟨⟨Z392,Z4740,Z392,Z392⟩,⟨(R u87 Z1228 87),Z5974,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2196,(R (R Z7383 u16 16) u80 80),Z2196,Z2196⟩,Z3328⟩,⟨⟨Z606,(R Z4915 u78 78),Z606,Z606⟩,⟨Z1450,(R Z6458 u30 30),Z1450,Z1450⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z7648 u28 28),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5158 u78 78),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6919 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z270 u38 38),Z4251,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1130,Z5464,Z1130,Z1130⟩,⟨(R u102 Z1981 102),(R (R Z7299 u16 16) u80 80),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u107 Z3042 107)⟩,⟨⟨Z460,Z4768,Z460,Z460⟩,⟨Z1279,(R Z6166 u64 64),Z1279,Z1279⟩,⟨(R u107 Z2228 107),Z7406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3399⟩,⟨⟨(R u109 Z659 109),Z4955,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1497,(R Z6582 u30 30),Z1497,Z1497⟩,⟨(R u113 Z2510 113),Z7676,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5221,Z1027,Z1027⟩,⟨Z1784,(R (R Z6992 u28 28) u30 30),Z1784,Z1784⟩,(R u56 Z2793 56)⟩,⟨⟨(R u87 Z329 87),Z4446,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1176 87),Z5611,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2043 u111 111),(R (R Z7337 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u109 Z3150 109)⟩,⟨⟨Z499,Z4803,Z499,Z499⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z6249 u16 16) u80 80),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7459 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3462⟩,⟨⟨(R Z749 u16 16),Z5011,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1547,(R Z6706 u64 64),Z1547,Z1547⟩,⟨(R u49 Z2528 49),(R (R Z7734 u28 28) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z5073 u78 78),Z905,Z905⟩,⟨Z1602,Z6781,Z1602,Z1602⟩,⟨(R u113 Z2604 113),(R Z7783 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,(R Z4122 u78 78),Z182,Z182⟩,⟨(R u87 Z1071 87),Z5302,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1863,(R (R Z7128 u28 28) u30 30),Z1863,Z1863⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z365,Z4567,Z365,Z365⟩,⟨(R u87 Z1199 87),Z5760,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u107 Z551 107),Z4870,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,Z6338,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z7592 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z5120 u78 78),Z936,Z936⟩,⟨Z1655,(R Z6850 u30 30),Z1655,Z1655⟩,⟨Z2670,(R Z7836 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),(R Z4188 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z5384,Z1114,Z1114⟩,⟨Z1889,(R Z7257 u30 30),Z1889,Z1889⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z402,Z4745,Z402,Z402⟩,⟨(R u87 Z1233 87),Z6014,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2203 u110 110),(R (R Z7388 u16 16) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3353⟩,⟨⟨(R Z613 u80 80),Z4926,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1461 u91 91) u124 124),Z6522,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u49 Z2490 49),(R Z7654 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3980 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R Z5177 u78 78),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6926 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u102 Z283 102),Z4274,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1134,Z5475,Z1134,Z1134⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z7315 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z471,Z4774,Z471,Z471⟩,⟨(R Z1301 u91 91),(R Z6194 u28 28),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2233 107),Z7428,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3432⟩,⟨⟨(R Z665 u78 78),Z4960,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1503,(R (R Z6598 u30 30) u64 64),Z1503,Z1503⟩,⟨(R u113 Z2514 113),(R Z7681 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩⟩,⟨⟨⟨Z149,(R Z4050 u78 78),Z149,Z149⟩,⟨Z1031,Z5240,Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z7003 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2830⟩,⟨⟨(R u87 Z334 87),Z4514,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1181 87),Z5624,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2048 u111 111),(R (R Z7341 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4812,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1337,(R (R Z6261 u16 16) u80 80),Z1337,Z1337⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z7503 u30 30),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3467⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5020,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1569 u78 78) u126 126),Z6719,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2532 49),(R (R Z7739 u28 28) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R Z5079 u78 78),Z920,Z920⟩,⟨(R u87 Z1612 87),Z6794,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2616 113),(R Z7787 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R Z4138 u78 78),Z188,Z188⟩,⟨(R u87 Z1083 87),Z5321,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1873,(R Z7141 u30 30),Z1873,Z1873⟩,(R Z2916 u59 59)⟩,⟨⟨(R Z377 u16 16),Z4620,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,Z5796,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u112 Z3300 112)⟩,⟨⟨(R Z587 u16 16),(R Z4904 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1357,(R Z6366 u30 30),Z1357,Z1357⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7601 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z981 87),(R Z5139 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1664,(R (R Z6855 u30 30) u64 64),Z1664,Z1664⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u65 Z232 65),Z4218,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,Z5432,Z1122,Z1122⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7270,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2982⟩,⟨⟨(R u1 Z414 1),(R Z4753 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1241,Z6110,Z1241,Z1241⟩,⟨(R u43 Z2210 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3382⟩,⟨⟨(R Z617 u80 80),Z4931,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,(R Z6542 u28 28),Z1466,Z1466⟩,⟨(R u49 Z2495 49),(R Z7658 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5199,Z1018,Z1018⟩,⟨Z1755,Z6939,Z1755,Z1755⟩,Z2734⟩,⟨⟨(R u102 Z292 102),Z4326,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1140,Z5498,Z1140,Z1140⟩,⟨(R (R u102 Z1995 102) u110 110),(R (R (R Z7323 u16 16) u30 30) u80 80),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,Z3105⟩,⟨⟨Z477,Z4783,Z477,Z477⟩,⟨(R Z1306 u91 91),Z6214,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2240 107),(R Z7448 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3437⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4982,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1510,Z6622,Z1510,Z1510⟩,⟨(R u113 Z2518 113),(R Z7693 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,⟨Z1035,Z5259,Z1035,Z1035⟩,⟨Z1833,(R (R Z7008 u30 30) u64 64),Z1833,Z1833⟩,(R u56 Z2841 56)⟩,⟨⟨(R u87 Z342 87),Z4528,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1187 87),Z5708,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),(R (R Z7345 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R Z511 u78 78),Z4831,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,(R (R Z6274 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u45 Z2300 45),Z7520,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5036,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 Z1573 27),(R (R Z6732 u16 16) u80 80),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2552 113),(R Z7759 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R Z5092 u78 78),Z926,Z926⟩,⟨(R Z1621 u91 91),(R Z6809 u30 30),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7792 u30 30),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z192,(R Z4152 u78 78),Z192,Z192⟩,⟨Z1098,Z5351,Z1098,Z1098⟩,⟨Z1879,(R (R Z7182 u16 16) u80 80),Z1879,Z1879⟩,(R u113 Z2930 113)⟩,⟨⟨Z382,(R Z4733 u78 78),Z382,Z382⟩,⟨(R u56 Z1219 56),Z5923,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2175,(R (R Z7373 u16 16) u80 80),Z2175,Z2175⟩,Z3323⟩,⟨⟨Z593,(R Z4910 u78 78),Z593,Z593⟩,⟨(R u27 Z1372 27),Z6386,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7639,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R Z5148 u78 78),Z992,Z992⟩,⟨Z1673,(R Z6892 u30 30),Z1673,Z1673⟩,(R u49 Z2694 49)⟩,⟨⟨Z249,Z4230,Z249,Z249⟩,⟨Z1126,Z5442,Z1126,Z1126⟩,⟨(R u102 Z1973 102),(R (R Z7294 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z4759 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1257 27),(R Z6134 u30 30),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u43 Z2218 43),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3393⟩,⟨⟨(R u45 Z631 45),Z4942,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1489 u30 30),(R Z6562 u28 28),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2506 113),Z7667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,Z5212,Z1023,Z1023⟩,⟨(R u102 Z1770 102),(R Z6973 u30 30),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u102 Z2770 102)⟩,⟨⟨Z318,Z4429,Z318,Z318⟩,⟨Z1145,Z5602,Z1145,Z1145⟩,⟨Z2020,(R (R Z7330 u16 16) u80 80),Z2020,Z2020⟩,(R u45 Z3121 45)⟩,⟨⟨Z484,Z4790,Z484,Z484⟩,⟨Z1317,(R (R Z6234 u16 16) u80 80),Z1317,Z1317⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7455 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3454⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨Z1516,Z6682,Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z7701 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩⟩,⟨⟨⟨Z173,Z4082,Z173,Z173⟩,⟨Z1039,Z5268,Z1039,Z1039⟩,⟨Z1849,(R (R Z7060 u16 16) u80 80),Z1849,Z1849⟩,(R u56 Z2847 56)⟩,⟨⟨Z348,Z4552,Z348,Z348⟩,⟨(R u87 Z1191 87),Z5718,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u102 Z2079 102),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u43 Z521 43),Z4850,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1345,Z6306,Z1345,Z1345⟩,⟨(R u45 Z2308 45),(R Z7533 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u27 Z1579 27),(R (R Z6765 u16 16) u80 80),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2556 113),(R Z7771 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26597 ok26597)
